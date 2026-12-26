import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Proof of H3: upper dyadic window 2^40 * v <= p * H^3 and p^2 * H <= 256 * v
bounded strictly below H / 20 via Filaseta second-difference subinterval covering
and elementary Chebyshev prime counting on p <= H / 4.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1_H3

open Filter Finset Classical
open scoped Topology BigOperators

/-- Exact polynomial identity for the second divided difference of `v / p^2`. -/
private lemma second_diff_identity {p₁ p₂ p₃ v : ℝ}
    (h1 : p₁ ≠ 0) (h2 : p₂ ≠ 0) (h3 : p₃ ≠ 0) :
    (p₂ - p₁) * (v / p₃ ^ 2 - v / p₂ ^ 2) - (p₃ - p₂) * (v / p₂ ^ 2 - v / p₁ ^ 2) =
      v * (p₂ - p₁) * (p₃ - p₂) * (p₃ - p₁) * (p₁ * p₂ + p₂ * p₃ + p₃ * p₁) /
        (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2) := by
  field_simp
  ring

/-- Strictly increasing functions on `Fin r` grow by at least the index gap. -/
private lemma strictMono_fin_add_le {r : ℕ} {f : Fin r → ℕ} (hf : StrictMono f)
    {i j : Fin r} (hij : i ≤ j) : f i + (j.val - i.val) ≤ f j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  have h : ∀ (d : ℕ) (h1 : i.val + d < r), f i + d ≤ f ⟨i.val + d, h1⟩ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro h1
      have hlt : f ⟨i.val + d, by omega⟩ < f ⟨i.val + d + 1, h1⟩ :=
        hf (show (⟨i.val + d, by omega⟩ : Fin r) < ⟨i.val + d + 1, h1⟩ by simp [Fin.lt_def])
      have heq : (⟨i.val + d + 1, h1⟩ : Fin r) = ⟨i.val + (d + 1), h1⟩ := by
        apply Fin.ext
        dsimp only
        omega
      rw [heq] at hlt
      have := ih (by omega)
      omega
  have h1 : i.val + d < r := by omega
  have h2 := h d h1
  have hfin : (⟨i.val + d, h1⟩ : Fin r) = j := Fin.ext hd.symm
  rw [hfin] at h2
  omega

/-- Elementary geometric sum bound for ratio `0 <= r < 1`. -/
private lemma geom_sum_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ range n, r ^ j ≤ 1 / (1 - r) := by
  have hsum : (1 - r) * ∑ j ∈ range n, r ^ j = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [le_div_iff₀ hpos, mul_comm]
  linarith only [hsum, hrn]

/-- Elementary geometric sum bound for ratio `r > 1`. -/
private lemma geom_sum_gt_one {r : ℝ} (hr1 : 1 < r) {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j ∈ range J, r ^ j ≤ r ^ (J - 1) * (1 / (1 - r⁻¹)) := by
  have hr0 : 0 < r := by linarith only [hr1]
  have hinv0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
  have hinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hrew : ∑ j ∈ range J, r ^ j = r ^ (J - 1) * ∑ i ∈ range J, (r⁻¹) ^ i := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun i => r ^ (J - 1) * (r⁻¹) ^ i) J]
    apply Finset.sum_congr rfl
    intro j hj
    have hlt : j < J := mem_range.mp hj
    have hexp : J - 1 - j + j = J - 1 := by omega
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hr0.ne'), ← pow_add, add_comm, hexp]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (geom_sum_le_of_lt_one hinv0 hinv1 J) (pow_nonneg hr0.le _)

/-- Triple gap bound from vanishing integer second divided difference. -/
private lemma triple_gap_prod_le {v H : ℕ} (hH : 100 ≤ H)
    (hv : (H : ℝ) ^ 3 / 100 ≤ (v : ℝ))
    {P : ℝ} (hP : (H : ℝ) / 4 ≤ P)
    {p1 p2 p3 q1 q2 q3 : ℕ}
    (hp12 : p1 < p2) (hp23 : p2 < p3)
    (hp1_lo : P ≤ (p1 : ℝ)) (hp1_hi : (p1 : ℝ) ≤ 2 * P)
    (hp2_lo : P ≤ (p2 : ℝ)) (hp2_hi : (p2 : ℝ) ≤ 2 * P)
    (hp3_lo : P ≤ (p3 : ℝ)) (hp3_hi : (p3 : ℝ) ≤ 2 * P)
    (hspan : (p3 : ℝ) - (p1 : ℝ) ≤ (1 / 2 : ℝ) * (P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ))
    (hu1_lo : (v : ℝ) < (p1 : ℝ) ^ 2 * (q1 : ℝ)) (hu1_hi : (p1 : ℝ) ^ 2 * (q1 : ℝ) ≤ (v : ℝ) + (H : ℝ))
    (hu2_lo : (v : ℝ) < (p2 : ℝ) ^ 2 * (q2 : ℝ)) (hu2_hi : (p2 : ℝ) ^ 2 * (q2 : ℝ) ≤ (v : ℝ) + (H : ℝ))
    (hu3_lo : (v : ℝ) < (p3 : ℝ) ^ 2 * (q3 : ℝ)) (hu3_hi : (p3 : ℝ) ^ 2 * (q3 : ℝ) ≤ (v : ℝ) + (H : ℝ)) :
    ((p2 : ℝ) - (p1 : ℝ)) * ((p3 : ℝ) - (p2 : ℝ)) ≤
      (64 / 3 : ℝ) * ((H : ℝ) / (v : ℝ)) * P ^ 2 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hH100 : (100 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : (0 : ℝ) < (H : ℝ) ^ 3 / 100 := by positivity
    linarith only [hv, this]
  have hPpos : (0 : ℝ) < P := by linarith only [hP, hHpos]
  have hP25 : (25 : ℝ) ≤ P := by linarith only [hP, hH100]
  let L : ℝ := (1 / 2 : ℝ) * (P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ)
  have hL3 : L ^ 3 = (1 / 8 : ℝ) * (P ^ 4 / (v : ℝ)) := by
    dsimp only [L]
    rw [mul_pow]
    have hbase : 0 ≤ P ^ 4 / (v : ℝ) := by positivity
    have hcube : ((P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = P ^ 4 / (v : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
      norm_num
    rw [hcube]
    norm_num
  let Δ1 : ℝ := (p2 : ℝ) - (p1 : ℝ)
  let Δ2 : ℝ := (p3 : ℝ) - (p2 : ℝ)
  let Δ : ℝ := (p3 : ℝ) - (p1 : ℝ)
  have hΔ_eq : Δ = Δ1 + Δ2 := by dsimp only [Δ, Δ1, Δ2]; ring
  have hΔ1_pos : 0 < Δ1 := by
    have : (p1 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp12
    dsimp only [Δ1]; linarith only [this]
  have hΔ2_pos : 0 < Δ2 := by
    have : (p2 : ℝ) < (p3 : ℝ) := by exact_mod_cast hp23
    dsimp only [Δ2]; linarith only [this]
  have hΔ_pos : 0 < Δ := by linarith only [hΔ_eq, hΔ1_pos, hΔ2_pos]
  have hΔ_le_L : Δ ≤ L := hspan
  let D : ℤ := ((p2 : ℤ) - (p1 : ℤ)) * ((q3 : ℤ) - (q2 : ℤ)) -
    ((p3 : ℤ) - (p2 : ℤ)) * ((q2 : ℤ) - (q1 : ℤ))
  let δ1 : ℝ := ((p1 : ℝ) ^ 2 * (q1 : ℝ) - (v : ℝ)) / (p1 : ℝ) ^ 2
  let δ2 : ℝ := ((p2 : ℝ) ^ 2 * (q2 : ℝ) - (v : ℝ)) / (p2 : ℝ) ^ 2
  let δ3 : ℝ := ((p3 : ℝ) ^ 2 * (q3 : ℝ) - (v : ℝ)) / (p3 : ℝ) ^ 2
  have hp1_pos : (0 : ℝ) < (p1 : ℝ) := by linarith only [hp1_lo, hPpos]
  have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by linarith only [hp2_lo, hPpos]
  have hp3_pos : (0 : ℝ) < (p3 : ℝ) := by linarith only [hp3_lo, hPpos]
  have hq1_eq : (q1 : ℝ) = (v : ℝ) / (p1 : ℝ) ^ 2 + δ1 := by
    dsimp only [δ1]; field_simp; ring
  have hq2_eq : (q2 : ℝ) = (v : ℝ) / (p2 : ℝ) ^ 2 + δ2 := by
    dsimp only [δ2]; field_simp; ring
  have hq3_eq : (q3 : ℝ) = (v : ℝ) / (p3 : ℝ) ^ 2 + δ3 := by
    dsimp only [δ3]; field_simp; ring
  have hδ1_lo : 0 ≤ δ1 := div_nonneg (by linarith only [hu1_lo]) (by positivity)
  have hδ2_lo : 0 ≤ δ2 := div_nonneg (by linarith only [hu2_lo]) (by positivity)
  have hδ3_lo : 0 ≤ δ3 := div_nonneg (by linarith only [hu3_lo]) (by positivity)
  have hδ1_hi : δ1 ≤ (H : ℝ) / P ^ 2 :=
    (div_le_div_of_nonneg_right (by linarith only [hu1_hi]) (by positivity)).trans
      (div_le_div_of_nonneg_left hHpos.le (by positivity) (pow_le_pow_left₀ hPpos.le hp1_lo 2))
  have hδ2_hi : δ2 ≤ (H : ℝ) / P ^ 2 :=
    (div_le_div_of_nonneg_right (by linarith only [hu2_hi]) (by positivity)).trans
      (div_le_div_of_nonneg_left hHpos.le (by positivity) (pow_le_pow_left₀ hPpos.le hp2_lo 2))
  have hδ3_hi : δ3 ≤ (H : ℝ) / P ^ 2 :=
    (div_le_div_of_nonneg_right (by linarith only [hu3_hi]) (by positivity)).trans
      (div_le_div_of_nonneg_left hHpos.le (by positivity) (pow_le_pow_left₀ hPpos.le hp3_lo 2))
  let M : ℝ := (v : ℝ) * Δ1 * Δ2 * Δ *
    ((p1 : ℝ) * (p2 : ℝ) + (p2 : ℝ) * (p3 : ℝ) + (p3 : ℝ) * (p1 : ℝ)) /
      ((p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 * (p3 : ℝ) ^ 2)
  let E : ℝ := Δ1 * δ3 + Δ2 * δ1 - Δ * δ2
  have hD_eq : (D : ℝ) = M + E := by
    have hD_cast : (D : ℝ) = Δ1 * ((q3 : ℝ) - (q2 : ℝ)) - Δ2 * ((q2 : ℝ) - (q1 : ℝ)) := by
      dsimp only [D, Δ1, Δ2]
      push_cast
      ring
    rw [hD_cast, hq1_eq, hq2_eq, hq3_eq]
    have hid := second_diff_identity hp1_pos.ne' hp2_pos.ne' hp3_pos.ne' (v := (v : ℝ))
    have hstep :
        Δ1 * ((v : ℝ) / (p3 : ℝ) ^ 2 + δ3 - ((v : ℝ) / (p2 : ℝ) ^ 2 + δ2)) -
          Δ2 * ((v : ℝ) / (p2 : ℝ) ^ 2 + δ2 - ((v : ℝ) / (p1 : ℝ) ^ 2 + δ1)) =
        ((p2 : ℝ) - (p1 : ℝ)) * ((v : ℝ) / (p3 : ℝ) ^ 2 - (v : ℝ) / (p2 : ℝ) ^ 2) -
          ((p3 : ℝ) - (p2 : ℝ)) * ((v : ℝ) / (p2 : ℝ) ^ 2 - (v : ℝ) / (p1 : ℝ) ^ 2) + E := by
      dsimp only [Δ1, Δ2, Δ, E]
      ring
    rw [hstep, hid]
  have hnum_lo : 3 * P ^ 2 ≤ (p1 : ℝ) * (p2 : ℝ) + (p2 : ℝ) * (p3 : ℝ) + (p3 : ℝ) * (p1 : ℝ) := by
    nlinarith only [hp1_lo, hp2_lo, hp3_lo, hPpos]
  have hnum_hi : (p1 : ℝ) * (p2 : ℝ) + (p2 : ℝ) * (p3 : ℝ) + (p3 : ℝ) * (p1 : ℝ) ≤ 12 * P ^ 2 := by
    nlinarith only [hp1_hi, hp2_hi, hp3_hi, hp1_pos, hp2_pos, hp3_pos]
  have hden_lo : P ^ 6 ≤ (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 * (p3 : ℝ) ^ 2 := by
    have ha : P ^ 2 ≤ (p1 : ℝ) ^ 2 := pow_le_pow_left₀ hPpos.le hp1_lo 2
    have hb : P ^ 2 ≤ (p2 : ℝ) ^ 2 := pow_le_pow_left₀ hPpos.le hp2_lo 2
    have hc : P ^ 2 ≤ (p3 : ℝ) ^ 2 := pow_le_pow_left₀ hPpos.le hp3_lo 2
    calc
      P ^ 6 = P ^ 2 * P ^ 2 * P ^ 2 := by ring
      _ ≤ (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 * (p3 : ℝ) ^ 2 :=
        mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hc (by positivity) (by positivity)
  have hden_hi : (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 * (p3 : ℝ) ^ 2 ≤ 64 * P ^ 6 := by
    have ha : (p1 : ℝ) ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ hp1_pos.le hp1_hi 2
    have hb : (p2 : ℝ) ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ hp2_pos.le hp2_hi 2
    have hc : (p3 : ℝ) ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ hp3_pos.le hp3_hi 2
    calc
      (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 * (p3 : ℝ) ^ 2
          ≤ (2 * P) ^ 2 * (2 * P) ^ 2 * (2 * P) ^ 2 :=
            mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hc (by positivity) (by positivity)
      _ = 64 * P ^ 6 := by ring
  have hM_lo : (3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2 * Δ) ≤ M := by
    dsimp only [M]
    have hcoeff : 0 ≤ (v : ℝ) * Δ1 * Δ2 * Δ := by positivity
    calc
      (3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2 * Δ)
          = ((v : ℝ) * Δ1 * Δ2 * Δ * (3 * P ^ 2)) / (64 * P ^ 6) := by field_simp
      _ ≤ ((v : ℝ) * Δ1 * Δ2 * Δ * ((p1 : ℝ) * (p2 : ℝ) + (p2 : ℝ) * (p3 : ℝ) + (p3 : ℝ) * (p1 : ℝ))) /
            (64 * P ^ 6) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_lo hcoeff) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_hi
  have hM_hi : M ≤ 3 / 8 := by
    have h12 : M ≤ (12 * (v : ℝ) / P ^ 4) * (Δ1 * Δ2 * Δ) := by
      dsimp only [M]
      have hcoeff : 0 ≤ (v : ℝ) * Δ1 * Δ2 * Δ := by positivity
      calc
        M ≤ ((v : ℝ) * Δ1 * Δ2 * Δ * (12 * P ^ 2)) / ((p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 * (p3 : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_hi hcoeff) (by positivity)
        _ ≤ ((v : ℝ) * Δ1 * Δ2 * Δ * (12 * P ^ 2)) / P ^ 6 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
        _ = (12 * (v : ℝ) / P ^ 4) * (Δ1 * Δ2 * Δ) := by field_simp
    have ham : Δ1 * Δ2 * Δ ≤ L ^ 3 / 4 := by
      have hsq : 4 * (Δ1 * Δ2) ≤ Δ ^ 2 := by
        rw [hΔ_eq]
        nlinarith only [sq_nonneg (Δ1 - Δ2)]
      have hcube : Δ ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hΔ_pos.le hΔ_le_L 3
      have hmul : 4 * (Δ1 * Δ2 * Δ) ≤ Δ ^ 3 := by
        have := mul_le_mul_of_nonneg_right hsq hΔ_pos.le
        linarith only [this, show Δ ^ 2 * Δ = Δ ^ 3 by ring]
      linarith only [hmul, hcube]
    calc
      M ≤ (12 * (v : ℝ) / P ^ 4) * (Δ1 * Δ2 * Δ) := h12
      _ ≤ (12 * (v : ℝ) / P ^ 4) * (L ^ 3 / 4) :=
          mul_le_mul_of_nonneg_left ham (by positivity)
      _ = 3 / 8 := by
          rw [hL3]
          field_simp
          ring
  have hM_nonneg : 0 ≤ M := by
    have : (0 : ℝ) ≤ (3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2 * Δ) := by positivity
    linarith only [hM_lo, this]
  have hE_abs : |E| ≤ Δ * ((H : ℝ) / P ^ 2) := by
    rw [abs_le]
    dsimp only [E]
    constructor
    · have h1e : 0 ≤ Δ1 * δ3 := mul_nonneg hΔ1_pos.le hδ3_lo
      have h2e : 0 ≤ Δ2 * δ1 := mul_nonneg hΔ2_pos.le hδ1_lo
      have h3e : Δ * δ2 ≤ Δ * ((H : ℝ) / P ^ 2) := mul_le_mul_of_nonneg_left hδ2_hi hΔ_pos.le
      linarith only [h1e, h2e, h3e]
    · have h1e : Δ1 * δ3 ≤ Δ1 * ((H : ℝ) / P ^ 2) := mul_le_mul_of_nonneg_left hδ3_hi hΔ1_pos.le
      have h2e : Δ2 * δ1 ≤ Δ2 * ((H : ℝ) / P ^ 2) := mul_le_mul_of_nonneg_left hδ1_hi hΔ2_pos.le
      have h3e : 0 ≤ Δ * δ2 := mul_nonneg hΔ_pos.le hδ2_lo
      rw [hΔ_eq]
      linarith only [h1e, h2e, h3e]
  have hLH_lt : L * ((H : ℝ) / P ^ 2) < 1 / 2 := by
    have hcube : (L * ((H : ℝ) / P ^ 2)) ^ 3 < (1 / 2 : ℝ) ^ 3 := by
      have hcalc : (L * ((H : ℝ) / P ^ 2)) ^ 3 = (H : ℝ) ^ 3 / (8 * (v : ℝ) * P ^ 2) := by
        rw [mul_pow, hL3]
        field_simp
      rw [hcalc, div_lt_iff₀ (by positivity)]
      have hPsq : (625 : ℝ) ≤ P ^ 2 := by nlinarith only [hP25]
      have hv100 : (H : ℝ) ^ 3 ≤ 100 * (v : ℝ) := by linarith only [hv]
      have hmul : 100 * (v : ℝ) < (v : ℝ) * P ^ 2 := by nlinarith only [hvpos, hPsq]
      linarith only [hv100, hmul, show (1 / 2 : ℝ) ^ 3 * (8 * (v : ℝ) * P ^ 2) = (v : ℝ) * P ^ 2 by ring]
    by_contra hge
    have hge' : (1 / 2 : ℝ) ≤ L * ((H : ℝ) / P ^ 2) := not_lt.mp hge
    have : (1 / 2 : ℝ) ^ 3 ≤ (L * ((H : ℝ) / P ^ 2)) ^ 3 := pow_le_pow_left₀ (by positivity) hge' 3
    linarith only [hcube, this]
  have hD_lt_one : |(D : ℝ)| < 1 := by
    have hΔL : Δ * ((H : ℝ) / P ^ 2) ≤ L * ((H : ℝ) / P ^ 2) :=
      mul_le_mul_of_nonneg_right hΔ_le_L (by positivity)
    have habs : |(D : ℝ)| ≤ M + |E| := by
      calc
        |(D : ℝ)| = |M + E| := by rw [hD_eq]
        _ ≤ |M| + |E| := abs_add_le M E
        _ = M + |E| := by rw [abs_of_nonneg hM_nonneg]
    linarith only [habs, hM_hi, hE_abs, hΔL, hLH_lt]
  have hD_zero : D = 0 := by
    have habs_int : |D| < 1 := by
      have : ((|D| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs] using hD_lt_one
      exact_mod_cast this
    rw [abs_lt] at habs_int
    omega
  have hM_le_E : M ≤ Δ * ((H : ℝ) / P ^ 2) := by
    have hME : M + E = 0 := by
      rw [← hD_eq, hD_zero]
      simp
    have hE_ge : -E ≤ |E| := neg_le_abs E
    linarith only [hME, hE_ge, hE_abs]
  have hstep : (3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2 * Δ) ≤ Δ * ((H : ℝ) / P ^ 2) :=
    hM_lo.trans hM_le_E
  have hcancel : (3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2) ≤ (H : ℝ) / P ^ 2 := by
    have : ((3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2)) * Δ ≤ ((H : ℝ) / P ^ 2) * Δ := by
      linarith only [hstep]
    exact le_of_mul_le_mul_right this hΔ_pos
  have hmul := mul_le_mul_of_nonneg_left hcancel
    (show (0 : ℝ) ≤ 64 * P ^ 4 / (3 * (v : ℝ)) by positivity)
  have hleft : (64 * P ^ 4 / (3 * (v : ℝ))) * ((3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2)) = Δ1 * Δ2 := by
    field_simp
  have hright : (64 * P ^ 4 / (3 * (v : ℝ))) * ((H : ℝ) / P ^ 2) =
      (64 / 3 : ℝ) * ((H : ℝ) / (v : ℝ)) * P ^ 2 := by
    field_simp
  linarith only [hmul, hleft, hright]

/-- Filaseta second-difference bound on the number of witness primes in a short subinterval. -/
private lemma subinterval_card_bound {v H : ℕ} (hH : 100 ≤ H)
    (hv : (H : ℝ) ^ 3 / 100 ≤ (v : ℝ))
    {P a : ℝ} (hP : (H : ℝ) / 4 ≤ P)
    {B : Finset ℕ} {q : ℕ → ℕ}
    (hB : ∀ p ∈ B,
      P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P ∧
      a ≤ (p : ℝ) ∧ (p : ℝ) ≤ a + (1 / 2 : ℝ) * (P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ) ∧
      (v : ℝ) < (p : ℝ) ^ 2 * (q p : ℝ) ∧ (p : ℝ) ^ 2 * (q p : ℝ) ≤ (v : ℝ) + (H : ℝ)) :
    (B.card : ℝ) ≤ 2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : (0 : ℝ) < (H : ℝ) ^ 3 / 100 := by positivity
    linarith only [hv, this]
  have hPpos : (0 : ℝ) < P := by linarith only [hP, hHpos]
  by_cases hsmall : B.card ≤ 2
  · have h2 : (B.card : ℝ) ≤ 2 := by exact_mod_cast hsmall
    have hnonneg : (0 : ℝ) ≤ 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P := by positivity
    linarith only [h2, hnonneg]
  have h3 : 3 ≤ B.card := by omega
  let r := B.card
  let e : Fin r ↪o ℕ := B.orderEmbOfFin rfl
  let m' := (r - 1) / 2
  let i1 : Fin r := ⟨0, by omega⟩
  let i2 : Fin r := ⟨m', by omega⟩
  let i3 : Fin r := ⟨r - 1, by omega⟩
  let p1 : ℕ := e i1
  let p2 : ℕ := e i2
  let p3 : ℕ := e i3
  have h1 := hB p1 (B.orderEmbOfFin_mem rfl i1)
  have h2 := hB p2 (B.orderEmbOfFin_mem rfl i2)
  have h3b := hB p3 (B.orderEmbOfFin_mem rfl i3)
  have hd1_nat : p1 + m' ≤ p2 := by
    simpa [i1, i2] using strictMono_fin_add_le e.strictMono (show i1 ≤ i2 by simp [i1, i2, Fin.le_def])
  have hd2_nat : p2 + (r - 1 - m') ≤ p3 := by
    simpa [i2, i3] using strictMono_fin_add_le e.strictMono (show i2 ≤ i3 by simp [i2, i3, Fin.le_def]; omega)
  have hp12 : p1 < p2 := by omega
  have hp23 : p2 < p3 := by omega
  have hspan : (p3 : ℝ) - (p1 : ℝ) ≤ (1 / 2 : ℝ) * (P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ) := by
    linarith only [h1.2.2.1, h3b.2.2.2.1]
  have hprod := triple_gap_prod_le hH hv hP hp12 hp23
    h1.1 h1.2.1 h2.1 h2.2.1 h3b.1 h3b.2.1 hspan
    h1.2.2.2.2.1 h1.2.2.2.2.2 h2.2.2.2.2.1 h2.2.2.2.2.2 h3b.2.2.2.2.1 h3b.2.2.2.2.2
  have hΔ1_ge : (m' : ℝ) ≤ (p2 : ℝ) - (p1 : ℝ) := by
    have : (p1 : ℝ) + (m' : ℝ) ≤ (p2 : ℝ) := by exact_mod_cast hd1_nat
    linarith only [this]
  have hΔ2_ge : (m' : ℝ) ≤ (p3 : ℝ) - (p2 : ℝ) := by
    have hstep : p2 + m' ≤ p3 := by omega
    have : (p2 : ℝ) + (m' : ℝ) ≤ (p3 : ℝ) := by exact_mod_cast hstep
    linarith only [this]
  have hr_le : (r : ℝ) - 2 ≤ 2 * (m' : ℝ) := by
    have hnat : r - 2 ≤ 2 * m' := by omega
    have hreal : ((r - 2 : ℕ) : ℝ) ≤ 2 * (m' : ℝ) := by exact_mod_cast hnat
    have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := Nat.cast_sub (by omega)
    linarith only [hreal, hcast]
  have hr_nonneg : 0 ≤ (r : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
    linarith only [this]
  have hm_nonneg : (0 : ℝ) ≤ (m' : ℝ) := by positivity
  have hm_sq : (m' : ℝ) ^ 2 ≤ ((p2 : ℝ) - (p1 : ℝ)) * ((p3 : ℝ) - (p2 : ℝ)) := by
    nlinarith only [hΔ1_ge, hΔ2_ge, hm_nonneg]
  have hsqrt_sq : (10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P) ^ 2 = 100 * ((H : ℝ) / (v : ℝ)) * P ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hnonneg : (0 : ℝ) ≤ ((H : ℝ) / (v : ℝ)) * P ^ 2 := by positivity
  have hr_sq : ((r : ℝ) - 2) ^ 2 ≤ (10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P) ^ 2 := by
    rw [hsqrt_sq]
    have h4 : ((r : ℝ) - 2) ^ 2 ≤ 4 * (m' : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hr_nonneg hr_le 2
      linarith only [this, show (2 * (m' : ℝ)) ^ 2 = 4 * (m' : ℝ) ^ 2 by ring]
    linarith only [h4, hm_sq, hprod, hnonneg]
  have hrhs_nonneg : 0 ≤ 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P := by positivity
  have hroot : (r : ℝ) - 2 ≤ 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P := by
    nlinarith only [hr_sq, hr_nonneg, hrhs_nonneg]
  linarith only [hroot]

/-- Dyadic block bound by covering `[P, 2*P)` with subintervals of length `L`. -/
private lemma dyadic_block_card_bound {v H : ℕ} (hH : 100 ≤ H)
    (hv : (H : ℝ) ^ 3 / 100 ≤ (v : ℝ))
    {P : ℝ} (hP : (H : ℝ) / 4 ≤ P)
    {B : Finset ℕ} {q : ℕ → ℕ}
    (hB : ∀ p ∈ B,
      P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P ∧
      (v : ℝ) < (p : ℝ) ^ 2 * (q p : ℝ) ∧ (p : ℝ) ^ 2 * (q p : ℝ) ≤ (v : ℝ) + (H : ℝ)) :
    (B.card : ℝ) ≤
      (1 + 2 * ((v : ℝ) / P) ^ (1 / 3 : ℝ)) * (2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : (0 : ℝ) < (H : ℝ) ^ 3 / 100 := by positivity
    linarith only [hv, this]
  have hPpos : (0 : ℝ) < P := by linarith only [hP, hHpos]
  let L : ℝ := (1 / 2 : ℝ) * (P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ)
  have hLpos : 0 < L := by positivity
  let K : ℕ := ⌊P / L⌋₊ + 1
  let sub : ℕ → Finset ℕ := fun s =>
    B.filter (fun p => P + (s : ℝ) * L ≤ (p : ℝ) ∧ (p : ℝ) ≤ P + ((s : ℝ) + 1) * L)
  have hcover : B ⊆ (range K).biUnion sub := by
    intro p hp
    have hpb := hB p hp
    let s : ℕ := ⌊((p : ℝ) - P) / L⌋₊
    have hs_lt : s < K := by
      dsimp only [s, K]
      have hlt : ((p : ℝ) - P) / L < P / L :=
        div_lt_div_of_pos_right (by linarith only [hpb.2.1]) hLpos
      have hle : ⌊((p : ℝ) - P) / L⌋₊ ≤ ⌊P / L⌋₊ := Nat.floor_mono hlt.le
      omega
    rw [mem_biUnion]
    refine ⟨s, mem_range.mpr hs_lt, mem_filter.mpr ⟨hp, ?_, ?_⟩⟩
    · have hfl : (s : ℝ) ≤ ((p : ℝ) - P) / L := Nat.floor_le (div_nonneg (by linarith only [hpb.1]) hLpos.le)
      have hmul : (s : ℝ) * L ≤ (p : ℝ) - P := (le_div_iff₀ hLpos).mp hfl
      linarith only [hmul]
    · have hfl : ((p : ℝ) - P) / L < (s : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul : (p : ℝ) - P < ((s : ℝ) + 1) * L := (div_lt_iff₀ hLpos).mp hfl
      linarith only [hmul]
  have hcard_le : (B.card : ℝ) ≤ ∑ s ∈ range K, ((sub s).card : ℝ) := by
    have hnat : B.card ≤ ∑ s ∈ range K, (sub s).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hterm : ∀ s ∈ range K, ((sub s).card : ℝ) ≤ 2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P := by
    intro s _
    apply subinterval_card_bound hH hv hP (a := P + (s : ℝ) * L) (q := q)
    intro p hp
    rw [mem_filter] at hp
    have hpb := hB p hp.1
    refine ⟨hpb.1, hpb.2.1.le, hp.2.1, ?_, hpb.2.2.1, hpb.2.2.2⟩
    dsimp only [L] at hp ⊢
    linarith only [hp.2.2]
  have hsum_le : ∑ s ∈ range K, ((sub s).card : ℝ) ≤
      (K : ℝ) * (2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P) := by
    calc
      ∑ s ∈ range K, ((sub s).card : ℝ)
          ≤ ∑ _s ∈ range K, (2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P) := Finset.sum_le_sum hterm
      _ = (K : ℝ) * (2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK_le : (K : ℝ) ≤ 1 + 2 * ((v : ℝ) / P) ^ (1 / 3 : ℝ) := by
    have hfl : (⌊P / L⌋₊ : ℝ) ≤ P / L := Nat.floor_le (by positivity)
    have hPL : P / L = 2 * ((v : ℝ) / P) ^ (1 / 3 : ℝ) := by
      dsimp only [L]
      have h1 : (P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ) * ((v : ℝ) / P) ^ (1 / 3 : ℝ) = P := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have hsimp : (P ^ 4 / (v : ℝ)) * ((v : ℝ) / P) = P ^ 3 := by field_simp
        rw [hsimp, ← Real.rpow_natCast P 3, ← Real.rpow_mul hPpos.le]
        norm_num
      rw [div_eq_iff (by positivity)]
      linarith only [h1]
    dsimp only [K]
    push_cast
    linarith only [hfl, hPL]
  exact hcard_le.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hK_le (by positivity)))

/-- Helper power inequalities for the dyadic geometric sums. -/
private lemma two_rpow_neg_third_le : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 4 / 5 := by
  have hcube : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) ≤ (4 / 5 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube

private lemma two_rpow_neg_two_thirds_le : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 2 / 3 := by
  have hcube : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) ≤ (2 / 3 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube

private lemma sixteen_rpow_two_thirds_le : (16 : ℝ) ^ (2 / 3 : ℝ) ≤ 8 := by
  have hcube : ((16 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) ≤ (8 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube


/-- Elementary bound `n^2 <= 2^n` for `n >= 4`. -/
private lemma nat_sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 3
    · subst hk; decide
    · have hk4 : 4 ≤ k := by omega
      have hih := ih hk4
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith only [hk4]
      nlinarith only [hih, hpow, h2k]

/-- Every prime in `(m, 2*m]` divides `choose (2*m) m`. -/
private lemma prime_dvd_centralBinom {m p : ℕ} (hp : p.Prime) (hgt : m < p) (hle : p ≤ 2 * m) :
    p ∣ Nat.choose (2 * m) m := by
  have hfac : Nat.choose (2 * m) m * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at h
    exact h
  have hdvd_2m : p ∣ (2 * m).factorial := hp.dvd_factorial.mpr hle
  have hndvd_m : ¬ p ∣ m.factorial := by
    rw [hp.dvd_factorial]
    omega
  rw [← hfac] at hdvd_2m
  rcases hp.dvd_mul.mp hdvd_2m with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h3 | h4
    · exact h3
    · exact absurd h4 hndvd_m
  · exact absurd h2 hndvd_m

/-- Dyadic Chebyshev prime counting bound: `j * pi(2^j, 2^(j+1)] <= 2^(j+1)`. -/
private lemma dyadic_primes_card_bound (j : ℕ) :
    j * ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 ^ (j + 1) := by
  let S : Finset ℕ := (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have hdvd : (∏ p ∈ S, p) ∣ Nat.choose (2 * 2 ^ j) (2 ^ j) := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (mem_filter.mp hp).2.prime
    · intro p hp
      rw [mem_filter, mem_Ioc] at hp
      have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      rw [h2] at hp
      exact prime_dvd_centralBinom hp.2 hp.1.1 hp.1.2
  have hchoose_pos : 0 < Nat.choose (2 * 2 ^ j) (2 ^ j) :=
    Nat.choose_pos (by omega)
  have hprod_le : ∏ p ∈ S, p ≤ 2 ^ (2 * 2 ^ j) := by
    have h1 : ∏ p ∈ S, p ≤ Nat.choose (2 * 2 ^ j) (2 ^ j) :=
      Nat.le_of_dvd hchoose_pos hdvd
    have h2 : Nat.choose (2 * 2 ^ j) (2 ^ j) ≤ ∑ k ∈ range (2 * 2 ^ j + 1), Nat.choose (2 * 2 ^ j) k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    rw [Nat.sum_range_choose] at h2
    exact h1.trans h2
  have hpow_le : (2 ^ j) ^ S.card ≤ ∏ p ∈ S, p := by
    calc
      (2 ^ j) ^ S.card = ∏ _p ∈ S, 2 ^ j := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p := by
        apply Finset.prod_le_prod'
        intro p hp
        exact (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have hpow2 : 2 ^ (j * S.card) ≤ 2 ^ (2 ^ (j + 1)) := by
    have h1 : 2 ^ (j * S.card) = (2 ^ j) ^ S.card := by rw [pow_mul]
    have h2 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
    rw [h1, ← h2]
    exact hpow_le.trans hprod_le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow2

/-- Elementary sum of powers of 2: `sum_{j < n} 2^(j+1) <= 2^(n+1)`. -/
private lemma sum_two_pow_succ_le (n : ℕ) :
    ∑ j ∈ range n, 2 ^ (j + 1) ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
    omega

/-- Deduce `2^14 <= Nat.log 2 H` from `2^17 <= Nat.log 2 v` and `v * (log2 v + 1)^5 <= H^5`. -/
private lemma log_H_ge_of_log_v_ge {v H : ℕ}
    (hlogv : 2 ^ 17 ≤ Nat.log 2 v)
    (hlog5 : v * (Nat.log 2 v + 1) ^ 5 ≤ H ^ 5) :
    2 ^ 14 ≤ Nat.log 2 H := by
  have hv_pos : 0 < v := by
    by_contra h0
    have hv0 : v = 0 := by omega
    rw [hv0, Nat.log_zero_right] at hlogv
    omega
  have h1 : 2 ^ (5 * 2 ^ 14) ≤ 2 ^ Nat.log 2 v :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 hv_pos.ne'
  have h3 : v ≤ v * (Nat.log 2 v + 1) ^ 5 :=
    Nat.le_mul_of_pos_right v (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have h4 : (2 ^ (2 ^ 14)) ^ 5 ≤ H ^ 5 := by
    rw [← pow_mul, mul_comm]
    exact h1.trans (h2.trans (h3.trans hlog5))
  have hH_ge : 2 ^ (2 ^ 14) ≤ H := by
    by_contra hlt
    have hlt' : H < 2 ^ (2 ^ 14) := Nat.lt_of_not_le hlt
    have hpow : H ^ 5 < (2 ^ (2 ^ 14)) ^ 5 := Nat.pow_lt_pow_left hlt' (by decide)
    exact absurd hpow (not_lt.mpr h4)
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) hH_ge

/-- Chebyshev bound `1000 * pi(H / 4) <= H` when `2^14 <= Nat.log 2 H`. -/
private lemma chebyshev_prime_quarter (H : ℕ) (hlogH : 2 ^ 14 ≤ Nat.log 2 H) :
    1000 * ((range (H / 4 + 1)).filter Nat.Prime).card ≤ H := by
  have hH_pos : 0 < H := by
    by_contra h0
    have hH0 : H = 0 := by omega
    rw [hH0, Nat.log_zero_right] at hlogH
    omega
  let Y : ℕ := H / 4
  have hK_ge : 2 ^ 13 ≤ Nat.log 2 Y := by
    have h1 : 2 ^ 13 + 2 ≤ Nat.log 2 H := by omega
    have h2 : 2 ^ (2 ^ 13 + 2) ≤ 2 ^ Nat.log 2 H := Nat.pow_le_pow_right (by decide) h1
    have h3 : 2 ^ Nat.log 2 H ≤ H := Nat.pow_log_le_self 2 hH_pos.ne'
    have h4 : 2 ^ (2 ^ 13 + 2) = 4 * 2 ^ (2 ^ 13) := by rw [pow_add]; ring
    have h5 : 4 * 2 ^ (2 ^ 13) ≤ H := by rw [← h4]; exact h2.trans h3
    have hY_ge : 2 ^ (2 ^ 13) ≤ Y :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by rw [mul_comm]; exact h5)
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) hY_ge
  let K : ℕ := Nat.log 2 Y
  have hY_pos : 0 < Y := by
    by_contra h0
    have hY0 : Y = 0 := by omega
    rw [hY0, Nat.log_zero_right] at hK_ge
    omega
  have h2K_le : 2 ^ K ≤ Y := Nat.pow_log_le_self 2 hY_pos.ne'
  have hY_lt : Y < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y
  let half : ℕ := K / 2
  have hhalf_ge : 2 ^ 12 ≤ half := by omega
  let P_all : Finset ℕ := (range (Y + 1)).filter Nat.Prime
  let P_lo : Finset ℕ := range (2 ^ half + 1)
  let J : Finset ℕ := Ico half (K + 1)
  have hsub : P_all ⊆ P_lo ∪ J.biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    rw [mem_union]
    by_cases hle : p ≤ 2 ^ half
    · left; exact mem_range.mpr (by omega)
    · right
      have hp_gt : 2 ^ half < p := Nat.lt_of_not_le hle
      have hp1_pos : 0 < p - 1 := by
        have h1 : 1 ≤ 2 ^ half := Nat.one_le_pow _ _ (by decide)
        omega
      let j : ℕ := Nat.log 2 (p - 1)
      have hj_le : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 hp1_pos.ne'
      have hj_lt : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
      have hj_ge_half : half ≤ j := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
      have hj_lt_K1 : j < K + 1 := by
        by_contra hge
        have hK1_le : K + 1 ≤ j := by omega
        have : 2 ^ (K + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hK1_le
        omega
      rw [mem_biUnion]
      exact ⟨j, mem_Ico.mpr ⟨hj_ge_half, hj_lt_K1⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hp.2⟩⟩
  have hcard : P_all.card ≤ (2 ^ half + 1) +
      ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
    calc
      P_all.card ≤ (P_lo ∪ J.biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)).card :=
        Finset.card_le_card hsub
      _ ≤ P_lo.card + (J.biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)).card :=
        Finset.card_union_le _ _
      _ ≤ (2 ^ half + 1) + ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left Finset.card_biUnion_le _
  have hsum_hi : half * ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 ^ (K + 2) := by
    rw [Finset.mul_sum]
    calc
      ∑ j ∈ J, half * ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card
          ≤ ∑ j ∈ J, j * ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
            apply Finset.sum_le_sum
            intro j hj
            exact Nat.mul_le_mul_right _ (mem_Ico.mp hj).1
      _ ≤ ∑ j ∈ J, 2 ^ (j + 1) := by
            apply Finset.sum_le_sum
            intro j _
            exact dyadic_primes_card_bound j
      _ ≤ ∑ j ∈ range (K + 1), 2 ^ (j + 1) := by
            apply Finset.sum_le_sum_of_subset
            intro j hj
            exact mem_range.mpr (mem_Ico.mp hj).2
      _ ≤ 2 ^ (K + 2) := sum_two_pow_succ_le (K + 1)
  have h4Y_le_H : 4 * Y ≤ H := Nat.mul_div_le H 4
  have hhi_bound : 2000 * ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ H := by
    have h1 : 2 ^ 12 * ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ H := by
      have h2K4 : 2 ^ (K + 2) = 4 * 2 ^ K := by rw [pow_succ, pow_succ]; ring
      calc
        2 ^ 12 * ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card
            ≤ half * ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card :=
              Nat.mul_le_mul_right _ hhalf_ge
        _ ≤ 2 ^ (K + 2) := hsum_hi
        _ = 4 * 2 ^ K := h2K4
        _ ≤ 4 * Y := Nat.mul_le_mul_left 4 h2K_le
        _ ≤ H := h4Y_le_H
    have h2000 : 2000 ≤ 2 ^ 12 := by decide
    exact (Nat.mul_le_mul_right _ h2000).trans h1
  have hlo_bound : 2000 * (2 ^ half + 1) ≤ H := by
    have hsub_exp : half + 12 ≤ K := by omega
    have hpow : 2 ^ (half + 12) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hsub_exp
    have hpow2 : 2 ^ (half + 12) = 2 ^ 12 * 2 ^ half := by rw [pow_add]; ring
    have hleH : 4096 * 2 ^ half ≤ H := by
      calc
        4096 * 2 ^ half = 2 ^ 12 * 2 ^ half := by norm_num
        _ = 2 ^ (half + 12) := hpow2.symm
        _ ≤ 2 ^ K := hpow
        _ ≤ Y := h2K_le
        _ ≤ H := Nat.div_le_self H 4
    have hhalf_pos : 1 ≤ 2 ^ half := Nat.one_le_pow _ _ (by decide)
    omega
  change 1000 * P_all.card ≤ H
  linarith only [hcard, hhi_bound, hlo_bound]

/-- Upper-window dyadic second-difference bound for `B` in `[max(H/4, 2^40*v/H^3), 16*sqrt(v/H)]`. -/
private lemma upper_window_card_lt {v H : ℕ}
    (hlogv : 2 ^ 17 ≤ Nat.log 2 v)
    (hH100 : 100 ≤ H)
    (hcube : H ^ 3 ≤ 100 * v)
    (hlog5 : v * (Nat.log 2 v + 1) ^ 5 ≤ H ^ 5)
    {B : Finset ℕ} {qB : ℕ → ℕ}
    (hB_prop : ∀ x ∈ B,
      max ((H : ℝ) / 4) ((2 : ℝ) ^ 40 * (v : ℝ) / (H : ℝ) ^ 3) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ 16 * Real.sqrt ((v : ℝ) / (H : ℝ)) ∧
      (v : ℝ) < (x : ℝ) ^ 2 * (qB x : ℝ) ∧ (x : ℝ) ^ 2 * (qB x : ℝ) ≤ (v : ℝ) + (H : ℝ)) :
    (B.card : ℝ) < (1 / 25 : ℝ) * (H : ℝ) := by
  have hlogH : 2 ^ 14 ≤ Nat.log 2 H := log_H_ge_of_log_v_ge hlogv hlog5
  have hH30 : 2 ^ 30 ≤ H := by
    have h1 : 30 ≤ Nat.log 2 H := by omega
    have h2 : 2 ^ 30 ≤ 2 ^ Nat.log 2 H := Nat.pow_le_pow_right (by decide) h1
    exact h2.trans (Nat.pow_log_le_self 2 (by omega))
  have hH30_r : (2 : ℝ) ^ 30 ≤ (H : ℝ) := by exact_mod_cast hH30
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hv_lo : (H : ℝ) ^ 3 / 100 ≤ (v : ℝ) := by
    have h : (H : ℝ) ^ 3 ≤ 100 * (v : ℝ) := by exact_mod_cast hcube
    linarith only [h]
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : (0 : ℝ) < (H : ℝ) ^ 3 / 100 := by positivity
    linarith only [hv_lo, this]
  let P0 : ℝ := max ((H : ℝ) / 4) ((2 : ℝ) ^ 40 * (v : ℝ) / (H : ℝ) ^ 3)
  let Pmax : ℝ := 16 * Real.sqrt ((v : ℝ) / (H : ℝ))
  have hP0_ge_H4 : (H : ℝ) / 4 ≤ P0 := le_max_left _ _
  have hP0_ge_cut : (2 : ℝ) ^ 40 * (v : ℝ) / (H : ℝ) ^ 3 ≤ P0 := le_max_right _ _
  have hP0_pos : 0 < P0 := lt_of_lt_of_le (by positivity) hP0_ge_H4
  have hexJ : ∃ n : ℕ, Pmax < (2 : ℝ) ^ n * P0 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Pmax / P0)
    refine ⟨n, ?_⟩
    have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    exact (div_lt_iff₀ hP0_pos).mp (hn.trans hlt)
  let J : ℕ := Nat.find hexJ
  have hJ_spec : Pmax < (2 : ℝ) ^ J * P0 := Nat.find_spec hexJ
  by_cases hJ0 : J = 0
  · rw [hJ0, pow_zero, one_mul] at hJ_spec
    have hB_empty : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hxb := hB_prop x hx
      dsimp only [P0, Pmax] at hJ_spec
      linarith only [hxb.1, hxb.2.1, hJ_spec]
    rw [hB_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  have hJ_pos : 1 ≤ J := by omega
  have hJ_min : (2 : ℝ) ^ (J - 1) * P0 ≤ Pmax := by
    have hlt : J - 1 < J := by omega
    exact le_of_not_gt (Nat.find_min hexJ hlt)
  let block : ℕ → Finset ℕ := fun j =>
    B.filter (fun x => (2 : ℝ) ^ j * P0 ≤ (x : ℝ) ∧ (x : ℝ) < (2 : ℝ) ^ (j + 1) * P0)
  have hB_cover : B ⊆ (range J).biUnion block := by
    intro x hx
    have hxb := hB_prop x hx
    have hex : ∃ j : ℕ, (x : ℝ) < (2 : ℝ) ^ (j + 1) * P0 :=
      ⟨J - 1, by
        have hJj : J - 1 + 1 = J := by omega
        rw [hJj]
        dsimp only [Pmax] at hJ_spec
        linarith only [hxb.2.1, hJ_spec]⟩
    let j := Nat.find hex
    have hj_hi : (x : ℝ) < (2 : ℝ) ^ (j + 1) * P0 := Nat.find_spec hex
    have hj_lt : j < J := by
      by_contra hge
      have hJj : J - 1 + 1 = J := by omega
      have hsat : (x : ℝ) < (2 : ℝ) ^ ((J - 1) + 1) * P0 := by
        rw [hJj]
        dsimp only [Pmax] at hJ_spec
        linarith only [hxb.2.1, hJ_spec]
      have hj_le : j ≤ J - 1 := Nat.find_min' hex hsat
      omega
    have hj_lo : (2 : ℝ) ^ j * P0 ≤ (x : ℝ) := by
      by_cases hj0 : j = 0
      · rw [hj0, pow_zero, one_mul]
        exact hxb.1
      · have hpred : j - 1 < j := by omega
        have hmin : (2 : ℝ) ^ (j - 1 + 1) * P0 ≤ (x : ℝ) := le_of_not_gt (Nat.find_min hex hpred)
        have hadd : j - 1 + 1 = j := by omega
        rwa [hadd] at hmin
    rw [mem_biUnion]
    exact ⟨j, mem_range.mpr hj_lt, mem_filter.mpr ⟨hx, hj_lo, hj_hi⟩⟩
  have hB_sum : (B.card : ℝ) ≤ ∑ j ∈ range J, ((block j).card : ℝ) := by
    have hnat : B.card ≤ ∑ j ∈ range J, (block j).card :=
      (Finset.card_le_card hB_cover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hblock_le : ∀ j ∈ range J,
      ((block j).card : ℝ) ≤
        2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * ((2 : ℝ) ^ j * P0) +
          4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j +
          20 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
            ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j := by
    intro j _
    set Pj : ℝ := (2 : ℝ) ^ j * P0
    have hPj_ge : (H : ℝ) / 4 ≤ Pj := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      dsimp only [Pj]
      nlinarith only [h1, hP0_ge_H4, hHpos]
    have hPj_pos : 0 < Pj := by linarith only [hPj_ge, hHpos]
    have hdy := dyadic_block_card_bound hH100 hv_lo hPj_ge (B := block j) (q := qB) (by
      intro x hx
      rw [mem_filter] at hx
      have hxb := hB_prop x hx.1
      refine ⟨hx.2.1, ?_, hxb.2.2.1, hxb.2.2.2⟩
      have h2eq : (2 : ℝ) ^ (j + 1) * P0 = 2 * Pj := by dsimp only [Pj]; rw [pow_succ]; ring
      linarith only [hx.2.2, h2eq])
    have hterm3 : ((v : ℝ) / Pj) ^ (1 / 3 : ℝ) =
        ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j := by
      dsimp only [Pj]
      have hdiv : (v : ℝ) / ((2 : ℝ) ^ j * P0) = ((v : ℝ) / P0) * ((2 : ℝ) ^ j)⁻¹ := by
        field_simp
      rw [hdiv, Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hterm4 :
        ((v : ℝ) / Pj) ^ (1 / 3 : ℝ) * Real.sqrt ((H : ℝ) / (v : ℝ)) * Pj =
          ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
            ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hvpos.le hPj_pos.le, Real.div_rpow hHpos.le hvpos.le]
      have hv_comb : (v : ℝ) ^ (1 / 3 : ℝ) / (v : ℝ) ^ (1 / 2 : ℝ) = (v : ℝ) ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_sub hvpos]
        norm_num
      have hP_comb : Pj / Pj ^ (1 / 3 : ℝ) = Pj ^ (2 / 3 : ℝ) := by
        rw [div_eq_iff (by positivity), ← Real.rpow_add hPj_pos,
          show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
      have hPj_split : Pj ^ (2 / 3 : ℝ) = P0 ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j := by
        dsimp only [Pj]
        rw [Real.mul_rpow (by positivity) hP0_pos.le, mul_comm]
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      calc
        (v : ℝ) ^ (1 / 3 : ℝ) / Pj ^ (1 / 3 : ℝ) * ((H : ℝ) ^ (1 / 2 : ℝ) / (v : ℝ) ^ (1 / 2 : ℝ)) * Pj
            = ((v : ℝ) ^ (1 / 3 : ℝ) / (v : ℝ) ^ (1 / 2 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) *
                (Pj / Pj ^ (1 / 3 : ℝ)) := by ring
        _ = (v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * Pj ^ (2 / 3 : ℝ) := by
            rw [hv_comb, hP_comb]
        _ = ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
              ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j := by rw [hPj_split]; ring
    have hexpand :
        (1 + 2 * ((v : ℝ) / Pj) ^ (1 / 3 : ℝ)) * (2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * Pj) =
          2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * Pj +
            4 * ((v : ℝ) / Pj) ^ (1 / 3 : ℝ) +
            20 * (((v : ℝ) / Pj) ^ (1 / 3 : ℝ) * Real.sqrt ((H : ℝ) / (v : ℝ)) * Pj) := by ring
    rw [hexpand, hterm4, hterm3] at hdy
    linarith only [hdy]
  have hsum4 :
      ∑ j ∈ range J, ((block j).card : ℝ) ≤
        (∑ _j ∈ range J, (2 : ℝ)) +
        (∑ j ∈ range J, 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * ((2 : ℝ) ^ j * P0)) +
        (∑ j ∈ range J, 4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j) +
        (∑ j ∈ range J, 20 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
          ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j) := by
    calc
      ∑ j ∈ range J, ((block j).card : ℝ)
          ≤ ∑ j ∈ range J, (2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * ((2 : ℝ) ^ j * P0) +
              4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j +
              20 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
                ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j) := Finset.sum_le_sum hblock_le
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hT1 : ∑ _j ∈ range J, (2 : ℝ) ≤ (1 / 1000 : ℝ) * (H : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2J_le_H : (2 : ℝ) ^ (J - 1) ≤ (H : ℝ) := by
      have h1 : (2 : ℝ) ^ (J - 1) * ((2 : ℝ) ^ 40 * (v : ℝ) / (H : ℝ) ^ 3) ≤ 16 * Real.sqrt ((v : ℝ) / (H : ℝ)) := by
        calc
          (2 : ℝ) ^ (J - 1) * ((2 : ℝ) ^ 40 * (v : ℝ) / (H : ℝ) ^ 3)
              ≤ (2 : ℝ) ^ (J - 1) * P0 := mul_le_mul_of_nonneg_left hP0_ge_cut (by positivity)
          _ ≤ Pmax := hJ_min
      have hsq : ((2 : ℝ) ^ (J - 1) * ((2 : ℝ) ^ 40 * (v : ℝ) / (H : ℝ) ^ 3)) ^ 2 ≤
          (16 * Real.sqrt ((v : ℝ) / (H : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have hrhs : (16 * Real.sqrt ((v : ℝ) / (H : ℝ))) ^ 2 = 256 * ((v : ℝ) / (H : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        norm_num
      rw [hrhs] at hsq
      have hlhs : ((2 : ℝ) ^ (J - 1) * ((2 : ℝ) ^ 40 * (v : ℝ) / (H : ℝ) ^ 3)) ^ 2 =
          ((2 : ℝ) ^ (J - 1)) ^ 2 * ((2 : ℝ) ^ 80 * (v : ℝ) ^ 2 / (H : ℝ) ^ 6) := by ring
      rw [hlhs] at hsq
      have hmul : ((2 : ℝ) ^ (J - 1)) ^ 2 * ((2 : ℝ) ^ 80 * (v : ℝ)) ≤ 256 * (H : ℝ) ^ 5 := by
        have hpos : (0 : ℝ) < (v : ℝ) / (H : ℝ) ^ 6 := by positivity
        have hre : ((2 : ℝ) ^ (J - 1)) ^ 2 * ((2 : ℝ) ^ 80 * (v : ℝ)) * ((v : ℝ) / (H : ℝ) ^ 6) ≤
            (256 * (H : ℝ) ^ 5) * ((v : ℝ) / (H : ℝ) ^ 6) := by
          have ha : ((2 : ℝ) ^ (J - 1)) ^ 2 * ((2 : ℝ) ^ 80 * (v : ℝ)) * ((v : ℝ) / (H : ℝ) ^ 6) =
              ((2 : ℝ) ^ (J - 1)) ^ 2 * ((2 : ℝ) ^ 80 * (v : ℝ) ^ 2 / (H : ℝ) ^ 6) := by ring
          have hb : (256 * (H : ℝ) ^ 5) * ((v : ℝ) / (H : ℝ) ^ 6) = 256 * ((v : ℝ) / (H : ℝ)) := by
            field_simp
          linarith only [hsq, ha, hb]
        exact le_of_mul_le_mul_right hre hpos
      have hv_ge : (H : ℝ) ^ 3 ≤ 100 * (v : ℝ) := by exact_mod_cast hcube
      have hsq2 : ((2 : ℝ) ^ (J - 1)) ^ 2 * (H : ℝ) ^ 3 ≤ (H : ℝ) ^ 2 * (H : ℝ) ^ 3 := by
        have h100 : ((2 : ℝ) ^ (J - 1)) ^ 2 * (100 * (v : ℝ)) ≤ (H : ℝ) ^ 2 * (H : ℝ) ^ 3 := by
          have hstep : ((2 : ℝ) ^ (J - 1)) ^ 2 * ((2 : ℝ) ^ 80 * (v : ℝ)) ≤ 256 * ((H : ℝ) ^ 2 * (H : ℝ) ^ 3) := by
            linarith only [hmul, show (H : ℝ) ^ 2 * (H : ℝ) ^ 3 = (H : ℝ) ^ 5 by ring]
          have hstep2 : ((2 : ℝ) ^ (J - 1)) ^ 2 * (256 * (100 * (v : ℝ))) ≤
              ((2 : ℝ) ^ (J - 1)) ^ 2 * ((2 : ℝ) ^ 80 * (v : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith only [hvpos]
          linarith only [hstep, hstep2]
        have hstep3 : ((2 : ℝ) ^ (J - 1)) ^ 2 * (H : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (J - 1)) ^ 2 * (100 * (v : ℝ)) :=
          mul_le_mul_of_nonneg_left hv_ge (by positivity)
        linarith only [h100, hstep3]
      have hsq3 : ((2 : ℝ) ^ (J - 1)) ^ 2 ≤ (H : ℝ) ^ 2 :=
        le_of_mul_le_mul_right hsq2 (by positivity)
      exact le_of_pow_le_pow_left₀ (by decide) hHpos.le hsq3
    have h2J_nat : 2 ^ (J - 1) ≤ H := by exact_mod_cast h2J_le_H
    have hJ_le : (J : ℝ) ≤ 5 + Real.sqrt (H : ℝ) := by
      by_cases hJ4 : J - 1 < 4
      · have hJ_r : (J : ℝ) ≤ 5 := by exact_mod_cast (show J ≤ 5 by omega)
        linarith only [hJ_r, Real.sqrt_nonneg (H : ℝ)]
      · have hsq_nat : (J - 1) ^ 2 ≤ H := (nat_sq_le_two_pow (J - 1) (by omega)).trans h2J_nat
        have hsq_r : ((J - 1 : ℕ) : ℝ) ^ 2 ≤ (H : ℝ) := by exact_mod_cast hsq_nat
        have hsqrt : ((J - 1 : ℕ) : ℝ) ≤ Real.sqrt (H : ℝ) := by
          calc
            ((J - 1 : ℕ) : ℝ) = Real.sqrt (((J - 1 : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (H : ℝ) := Real.sqrt_le_sqrt hsq_r
        have hcast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) hJ_pos
        linarith only [hsqrt, hcast]
    have hsqrt_le : Real.sqrt (H : ℝ) ≤ (H : ℝ) / (2 : ℝ) ^ 15 := by
      have hsq : (H : ℝ) ≤ ((H : ℝ) / (2 : ℝ) ^ 15) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        have h30 : ((2 : ℝ) ^ 15) ^ 2 = (2 : ℝ) ^ 30 := by ring
        nlinarith only [hH30_r, hHpos, h30]
      calc
        Real.sqrt (H : ℝ) ≤ Real.sqrt (((H : ℝ) / (2 : ℝ) ^ 15) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (H : ℝ) / (2 : ℝ) ^ 15 := Real.sqrt_sq (by positivity)
    linarith only [hJ_le, hsqrt_le, hH30_r]
  have hT2 : ∑ j ∈ range J, 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * ((2 : ℝ) ^ j * P0) ≤
      (1 / 1000 : ℝ) * (H : ℝ) := by
    have hfactor :
        ∑ j ∈ range J, 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * ((2 : ℝ) ^ j * P0) =
          10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P0 * ∑ j ∈ range J, (2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hfactor]
    have hgeom : ∑ j ∈ range J, (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (J - 1) * 2 := by
      have h := geom_sum_gt_one (r := (2 : ℝ)) (by norm_num) hJ_pos
      have hinv : (1 : ℝ) / (1 - (2 : ℝ)⁻¹) = 2 := by norm_num
      rwa [hinv] at h
    have hprod : Real.sqrt ((H : ℝ) / (v : ℝ)) * Real.sqrt ((v : ℝ) / (H : ℝ)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : (H : ℝ) / (v : ℝ) * ((v : ℝ) / (H : ℝ)) = 1 := by field_simp
      rw [this, Real.sqrt_one]
    have h320 :
        10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P0 * ∑ j ∈ range J, (2 : ℝ) ^ j ≤ 320 := by
      calc
        10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P0 * ∑ j ∈ range J, (2 : ℝ) ^ j
            ≤ 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P0 * ((2 : ℝ) ^ (J - 1) * 2) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 20 * Real.sqrt ((H : ℝ) / (v : ℝ)) * ((2 : ℝ) ^ (J - 1) * P0) := by ring
        _ ≤ 20 * Real.sqrt ((H : ℝ) / (v : ℝ)) * (16 * Real.sqrt ((v : ℝ) / (H : ℝ))) :=
              mul_le_mul_of_nonneg_left hJ_min (by positivity)
        _ = 320 * (Real.sqrt ((H : ℝ) / (v : ℝ)) * Real.sqrt ((v : ℝ) / (H : ℝ))) := by ring
        _ = 320 := by rw [hprod, mul_one]
    linarith only [h320, hH30_r]
  have hT3 :
      ∑ j ∈ range J, 4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j ≤
        (1 / 400 : ℝ) * (H : ℝ) := by
    rw [← Finset.mul_sum]
    have hgeom : ∑ j ∈ range J, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j ≤ 5 := by
      have h1 : ∑ j ∈ range J, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j ≤ ∑ j ∈ range J, (4 / 5 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (by positivity) two_rpow_neg_third_le j
      have h2 := geom_sum_le_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num) (by norm_num) J
      have h5 : (1 : ℝ) / (1 - (4 / 5 : ℝ)) = 5 := by norm_num
      linarith only [h1, h2, h5]
    have hrpow : ((v : ℝ) / P0) ^ (1 / 3 : ℝ) ≤ (H : ℝ) / (2 : ℝ) ^ 13 := by
      have hle : (v : ℝ) / P0 ≤ ((H : ℝ) / (2 : ℝ) ^ 13) ^ (3 : ℕ) := by
        have h1 : (v : ℝ) / P0 ≤ (v : ℝ) / ((2 : ℝ) ^ 40 * (v : ℝ) / (H : ℝ) ^ 3) :=
          div_le_div_of_nonneg_left hvpos.le (by positivity) hP0_ge_cut
        have h2 : (v : ℝ) / ((2 : ℝ) ^ 40 * (v : ℝ) / (H : ℝ) ^ 3) = (H : ℝ) ^ 3 / (2 : ℝ) ^ 40 := by
          field_simp
        rw [h2] at h1
        have h3 : (H : ℝ) ^ 3 / (2 : ℝ) ^ 40 ≤ ((H : ℝ) / (2 : ℝ) ^ 13) ^ (3 : ℕ) := by
          rw [div_pow]
          have h39 : ((2 : ℝ) ^ 13) ^ 3 = (2 : ℝ) ^ 39 := by ring
          rw [h39]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          norm_num
        exact h1.trans h3
      calc
        ((v : ℝ) / P0) ^ (1 / 3 : ℝ) ≤ (((H : ℝ) / (2 : ℝ) ^ 13) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
        _ = (H : ℝ) / (2 : ℝ) ^ 13 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
    have hmul :
        4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ∑ j ∈ range J, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j ≤
          4 * ((H : ℝ) / (2 : ℝ) ^ 13) * 5 := by
      calc
        4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ∑ j ∈ range J, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j
            ≤ 4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * 5 :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ 4 * ((H : ℝ) / (2 : ℝ) ^ 13) * 5 := by linarith only [hrpow]
    linarith only [hmul, hHpos]
  have hT4 :
      ∑ j ∈ range J,
          20 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
            ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j ≤ (1 / 33 : ℝ) * (H : ℝ) := by
    rw [← Finset.mul_sum]
    have hr1 : (1 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have hgeom : ∑ j ∈ range J, ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j ≤
        ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (J - 1) * 3 := by
      have hg := geom_sum_gt_one hr1 hJ_pos
      have hinv_eq : ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ = (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have hinv_le : ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ ≤ 2 / 3 := by
        rw [hinv_eq]
        exact two_rpow_neg_two_thirds_le
      have hfrac : 1 / (1 - ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹) ≤ 3 := by
        have hpos : 0 < 1 - ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by linarith only [hinv_le]
        rw [div_le_iff₀ hpos]
        linarith only [hinv_le]
      exact hg.trans (mul_le_mul_of_nonneg_left hfrac (by positivity))
    have hPtop : P0 ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (J - 1) =
        ((2 : ℝ) ^ (J - 1) * P0) ^ (2 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hP0_pos.le, mul_comm]
      congr 1
      rw [← Real.rpow_natCast (2 : ℝ) (J - 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hPmax_rpow : ((2 : ℝ) ^ (J - 1) * P0) ^ (2 / 3 : ℝ) ≤
        8 * ((v : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ))) := by
      have h1 : ((2 : ℝ) ^ (J - 1) * P0) ^ (2 / 3 : ℝ) ≤ Pmax ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hJ_min (by positivity)
      have h2 : Pmax ^ (2 / 3 : ℝ) =
          (16 : ℝ) ^ (2 / 3 : ℝ) * ((v : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ))) := by
        dsimp only [Pmax]
        rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (2 / 3 : ℝ) = 1 / 3 by norm_num,
          Real.div_rpow hvpos.le hHpos.le]
        congr 1
        rw [div_eq_mul_inv, ← Real.rpow_neg hHpos.le]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right sixteen_rpow_two_thirds_le (by positivity))
    have hvH_comb :
        (v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) *
          ((v : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ))) = ((v : ℝ) * (H : ℝ)) ^ (1 / 6 : ℝ) := by
      have hv1 : (v : ℝ) ^ (-(1 / 6 : ℝ)) * (v : ℝ) ^ (1 / 3 : ℝ) = (v : ℝ) ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hvpos]; norm_num
      have hH1 : (H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ)) = (H : ℝ) ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hHpos]; norm_num
      rw [Real.mul_rpow hvpos.le hHpos.le]
      calc
        (v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) *
            ((v : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ)))
            = ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (v : ℝ) ^ (1 / 3 : ℝ)) *
              ((H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
        _ = (v : ℝ) ^ (1 / 6 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) := by rw [hv1, hH1]
    have hvH_le : ((v : ℝ) * (H : ℝ)) ^ (1 / 6 : ℝ) ≤ (H : ℝ) / (2 : ℝ) ^ 14 := by
      have hlog_ge : 2 ^ 17 ≤ Nat.log 2 v + 1 := by omega
      have h84_nat : v * 2 ^ 84 ≤ H ^ 5 := by
        have hpow : 2 ^ 84 ≤ (Nat.log 2 v + 1) ^ 5 := by
          have h1 : 2 ^ 84 ≤ (2 ^ 17) ^ 5 := by
            rw [← pow_mul]
            exact Nat.pow_le_pow_right (by decide) (by decide)
          have h2 : (2 ^ 17) ^ 5 ≤ (Nat.log 2 v + 1) ^ 5 := Nat.pow_le_pow_left hlog_ge 5
          exact h1.trans h2
        exact (Nat.mul_le_mul_left v hpow).trans hlog5
      have h84_r : (v : ℝ) * (2 : ℝ) ^ 84 ≤ (H : ℝ) ^ 5 := by exact_mod_cast h84_nat
      have h6 : (v : ℝ) * (H : ℝ) ≤ ((H : ℝ) / (2 : ℝ) ^ 14) ^ (6 : ℕ) := by
        rw [div_pow]
        have h84 : ((2 : ℝ) ^ 14) ^ 6 = (2 : ℝ) ^ 84 := by ring
        rw [h84, le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right h84_r hHpos.le
        linarith only [hmul, show (v : ℝ) * (2 : ℝ) ^ 84 * (H : ℝ) = (v : ℝ) * (H : ℝ) * (2 : ℝ) ^ 84 by ring,
          show (H : ℝ) ^ 5 * (H : ℝ) = (H : ℝ) ^ 6 by ring]
      calc
        ((v : ℝ) * (H : ℝ)) ^ (1 / 6 : ℝ) ≤ (((H : ℝ) / (2 : ℝ) ^ 14) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h6 (by positivity)
        _ = (H : ℝ) / (2 : ℝ) ^ 14 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
    calc
      20 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
          ∑ j ∈ range J, ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j
          ≤ 20 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
              (((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (J - 1) * 3) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 60 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ)) *
            (P0 ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (J - 1)) := by ring
      _ = 60 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ)) *
            ((2 : ℝ) ^ (J - 1) * P0) ^ (2 / 3 : ℝ) := by rw [hPtop]
      _ ≤ 60 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ)) *
            (8 * ((v : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hPmax_rpow (by positivity)
      _ = 480 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) *
            ((v : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ)))) := by ring
      _ = 480 * ((v : ℝ) * (H : ℝ)) ^ (1 / 6 : ℝ) := by rw [hvH_comb]
      _ ≤ 480 * ((H : ℝ) / (2 : ℝ) ^ 14) := by linarith only [hvH_le]
      _ ≤ (1 / 33 : ℝ) * (H : ℝ) := by linarith only [hHpos]
  linarith only [hB_sum, hsum4, hT1, hT2, hT3, hT4, hHpos]

/-- Main theorem proving H3. -/
private lemma upper_window_bound {v H : ℕ}
    (hlogv : 2 ^ 17 ≤ Nat.log 2 v)
    (hH100 : 100 ≤ H)
    (hcube : H ^ 3 ≤ 100 * v)
    (hlog5 : v * (Nat.log 2 v + 1) ^ 5 ≤ H ^ 5) :
    let witnessPrimes := (range (v + H + 1)).filter
      (fun p => p.Prime ∧ ∃ u ∈ Ioc v (v + H), p ^ 2 ∣ u)
    20 * (witnessPrimes.filter (fun p => 2 ^ 40 * v ≤ p * H ^ 3 ∧ p ^ 2 * H ≤ 256 * v)).card < H := by
  have hlogH : 2 ^ 14 ≤ Nat.log 2 H := log_H_ge_of_log_v_ge hlogv hlog5
  let W : Finset ℕ := (range (v + H + 1)).filter
    (fun p => p.Prime ∧ ∃ u ∈ Ioc v (v + H), p ^ 2 ∣ u)
  let Ball : Finset ℕ := W.filter (fun p => 2 ^ 40 * v ≤ p * H ^ 3 ∧ p ^ 2 * H ≤ 256 * v)
  let Bsmall : Finset ℕ := Ball.filter (fun p => p ≤ H / 4)
  let Bbig : Finset ℕ := Ball.filter (fun p => H / 4 < p)
  have hsplit : Ball.card ≤ Bsmall.card + Bbig.card := by
    have hsub : Ball ⊆ Bsmall ∪ Bbig := by
      intro p hp
      by_cases hle : p ≤ H / 4
      · exact mem_union_left Bbig (mem_filter.mpr ⟨hp, hle⟩)
      · exact mem_union_right Bsmall (mem_filter.mpr ⟨hp, Nat.lt_of_not_le hle⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le Bsmall Bbig)
  have hsmall_le : 1000 * Bsmall.card ≤ H := by
    have hsub : Bsmall ⊆ (range (H / 4 + 1)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpBall, hple⟩ := mem_filter.mp hp
      obtain ⟨hpW, _⟩ := mem_filter.mp hpBall
      obtain ⟨_, hpPrime, _⟩ := mem_filter.mp hpW
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpPrime⟩
    exact (Nat.mul_le_mul_left 1000 (Finset.card_le_card hsub)).trans (chebyshev_prime_quarter H hlogH)
  have hex_u : ∀ x ∈ Bbig, ∃ u ∈ Ioc v (v + H), x ^ 2 ∣ u := by
    intro x hx
    obtain ⟨hxBall, _⟩ := mem_filter.mp hx
    obtain ⟨hxW, _⟩ := mem_filter.mp hxBall
    exact (mem_filter.mp hxW).2.2
  let qB : ℕ → ℕ := fun x => if hx : x ∈ Bbig then Classical.choose (hex_u x hx) / x ^ 2 else 0
  have hBbig_prop : ∀ x ∈ Bbig,
      max ((H : ℝ) / 4) ((2 : ℝ) ^ 40 * (v : ℝ) / (H : ℝ) ^ 3) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ 16 * Real.sqrt ((v : ℝ) / (H : ℝ)) ∧
      (v : ℝ) < (x : ℝ) ^ 2 * (qB x : ℝ) ∧ (x : ℝ) ^ 2 * (qB x : ℝ) ≤ (v : ℝ) + (H : ℝ) := by
    intro x hx
    obtain ⟨hxBall, hx_gt⟩ := mem_filter.mp hx
    obtain ⟨_, hx_lo, hx_hi⟩ := mem_filter.mp hxBall
    have hspec := Classical.choose_spec (hex_u x hx)
    set u := Classical.choose (hex_u x hx)
    have hu_eq : x ^ 2 * qB x = u := by
      simp only [qB, hx, ↓reduceDIte]
      exact Nat.mul_div_cancel' hspec.2
    have hI := mem_Ioc.mp hspec.1
    have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
    refine ⟨max_le ?_ ?_, ?_, ?_, ?_⟩
    · have h4 : H < 4 * x := by omega
      have h4r : (H : ℝ) < 4 * (x : ℝ) := by exact_mod_cast h4
      linarith only [h4r]
    · rw [div_le_iff₀ (by positivity)]
      exact_mod_cast hx_lo
    · have hsq : (x : ℝ) ^ 2 ≤ (16 * Real.sqrt ((v : ℝ) / (H : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h1 : (x : ℝ) ^ 2 * (H : ℝ) ≤ 256 * (v : ℝ) := by exact_mod_cast hx_hi
        have h2 : (x : ℝ) ^ 2 ≤ 256 * (v : ℝ) / (H : ℝ) := (le_div_iff₀ hHpos).mpr h1
        linarith only [h2, show (16 : ℝ) ^ 2 * ((v : ℝ) / (H : ℝ)) = 256 * (v : ℝ) / (H : ℝ) by ring]
      exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq
    · have h1 : (v : ℝ) < (u : ℝ) := by exact_mod_cast hI.1
      have h2 : ((x : ℝ) ^ 2 * (qB x : ℝ)) = (u : ℝ) := by exact_mod_cast hu_eq
      linarith only [h1, h2]
    · have h1 : (u : ℝ) ≤ (v : ℝ) + (H : ℝ) := by exact_mod_cast hI.2
      have h2 : ((x : ℝ) ^ 2 * (qB x : ℝ)) = (u : ℝ) := by exact_mod_cast hu_eq
      linarith only [h1, h2]
  have hbig_lt := upper_window_card_lt hlogv hH100 hcube hlog5 hBbig_prop
  have hbig_nat : 25 * Bbig.card < H := by
    have h1 : (25 : ℝ) * (Bbig.card : ℝ) < (H : ℝ) := by linarith only [hbig_lt]
    exact_mod_cast h1
  change 20 * Ball.card < H
  linarith only [hsplit, hsmall_le, hbig_nat]

end OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  refine ⟨2 ^ (2 ^ 17), fun v H hv hH100 hcube hlog5 => ?_⟩
  have hlogv : 2 ^ 17 ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by decide : 1 < 2) hv
  exact OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1_H3.upper_window_bound hlogv hH100 hcube hlog5
