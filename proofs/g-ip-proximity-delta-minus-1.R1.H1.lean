import OMAReductions.R_g_ip_proximity_delta_minus_1_R1
import Mathlib

-- Credit: @longvvy
-- Credit: @Qwert-ly

/-!
Proof of `g-ip-proximity-delta-minus-1.R1.H1`:
For an `m × n` integer matrix `A` with `n - m ≤ 2`, maximal minor gcd `1`, and maximal minors
bounded in absolute value by `Δ ≥ 2`, any kernel vector `y ∈ ker_ℝ(A)` whose rounded box
`∏ j, [⌊min 0 (y j)⌋, ⌈max 0 (y j)⌉]` contains no nonzero integer kernel vector satisfies
`∀ j, |y j| ≤ Δ - 1`.
-/

namespace OMA.IPProximityH1

open OMA.S_g_ip_proximity_delta_minus_1
open Matrix

/-! ### Part 1: Elementary integer ceiling lemma and the 2-Point Covering Lemma -/

private lemma le_ceil_iff_lt_add_one {w : ℤ} {r : ℝ} :
    w ≤ ⌈r⌉ ↔ (w : ℝ) < r + 1 := by
  constructor
  · intro h
    have h1 : (⌈r⌉ : ℝ) < r + 1 := Int.ceil_lt_add_one r
    have h2 : (w : ℝ) ≤ (⌈r⌉ : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 : ⌈r⌉ ≤ w - 1 := by omega
    have h2 : r ≤ ((w - 1 : ℤ) : ℝ) := Int.ceil_le.mp h1
    push_cast at h2
    linarith

private lemma farkas_det_bound {Δ a₁ c₁ a₂ c₂ a c : ℤ}
    (ha₁_lo : 1 ≤ a₁) (ha₁_hi : a₁ ≤ Δ)
    (hc₁_lo : 0 ≤ c₁)
    (ha₂_lo : 0 ≤ a₂)
    (hc₂_lo : 1 ≤ c₂) (hc₂_hi : c₂ ≤ Δ)
    (ha_hi : a ≤ Δ) (hc_hi : c ≤ Δ)
    (hD_lo : 1 ≤ a₁ * c₂ - c₁ * a₂) (hD_hi : a₁ * c₂ - c₁ * a₂ ≤ Δ)
    (hD1_lo : 0 ≤ a * c₂ - c * a₂) (hD1_hi : a * c₂ - c * a₂ ≤ Δ)
    (hD2_lo : 0 ≤ a₁ * c - c₁ * a) (hD2_hi : a₁ * c - c₁ * a ≤ Δ) :
    (a₁ - 1) * (a * c₂ - c * a₂) + (c₂ - 1) * (a₁ * c - c₁ * a) ≤
      (Δ - 1) * (a₁ * c₂ - c₁ * a₂) := by
  set D := a₁ * c₂ - c₁ * a₂
  set D₁ := a * c₂ - c * a₂
  set D₂ := a₁ * c - c₁ * a
  have hrow1 : a₁ * D₁ + a₂ * D₂ = a * D := by dsimp [D, D₁, D₂]; ring
  have hrow2 : c₁ * D₁ + c₂ * D₂ = c * D := by dsimp [D, D₁, D₂]; ring
  have hrow1_le : a₁ * D₁ + a₂ * D₂ ≤ Δ * D := by
    rw [hrow1]; exact mul_le_mul_of_nonneg_right ha_hi (by omega)
  have hrow2_le : c₁ * D₁ + c₂ * D₂ ≤ Δ * D := by
    rw [hrow2]; exact mul_le_mul_of_nonneg_right hc_hi (by omega)
  by_cases ha1_eq : a₁ = 1
  · have hmul : c₂ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤ c₂ * ((Δ - 1) * D) := by
      have h1 : c₂ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) = (c₂ - 1) * (c₂ * D₂) := by
        rw [ha1_eq]; ring
      have h2 : c₂ * D₂ ≤ Δ * D := by nlinarith
      have h3 : (c₂ - 1) * (c₂ * D₂) ≤ (c₂ - 1) * (Δ * D) :=
        mul_le_mul_of_nonneg_left h2 (by omega)
      nlinarith
    exact le_of_mul_le_mul_left hmul (by omega : (0 : ℤ) < c₂)
  by_cases hc2_eq : c₂ = 1
  · have hmul : a₁ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤ a₁ * ((Δ - 1) * D) := by
      have h1 : a₁ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) = (a₁ - 1) * (a₁ * D₁) := by
        rw [hc2_eq]; ring
      have h2 : a₁ * D₁ ≤ Δ * D := by nlinarith
      have h3 : (a₁ - 1) * (a₁ * D₁) ≤ (a₁ - 1) * (Δ * D) :=
        mul_le_mul_of_nonneg_left h2 (by omega)
      nlinarith
    exact le_of_mul_le_mul_left hmul (by omega : (0 : ℤ) < a₁)
  by_cases hsum : a₁ + c₂ - 2 ≤ D - 1
  · nlinarith
  · -- Here a₁ ≥ 2, c₂ ≥ 2, and a₁ + c₂ - 2 ≥ D, so c₁ * a₂ ≥ (a₁ - 1)*(c₂ - 1) + 1
    set Dw₁ := (a₁ - 1) * c₂ - c₁ * (c₂ - 1)
    set Dw₂ := a₁ * (c₂ - 1) - (a₁ - 1) * a₂
    by_cases h1 : Dw₁ < 0
    · have hmul : c₂ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤ c₂ * ((Δ - 1) * D) := by
        have hstep1 : c₂ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤
            (c₂ - 1) * (c₁ * D₁ + c₂ * D₂) := by
          have : (a₁ - 1) * c₂ ≤ c₁ * (c₂ - 1) := by dsimp [Dw₁] at h1; omega
          nlinarith
        have hstep2 : (c₂ - 1) * (c₁ * D₁ + c₂ * D₂) ≤ (c₂ - 1) * (Δ * D) :=
          mul_le_mul_of_nonneg_left hrow2_le (by omega)
        nlinarith
      exact le_of_mul_le_mul_left hmul (by omega : (0 : ℤ) < c₂)
    by_cases h2 : Dw₂ < 0
    · have hmul : a₁ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤ a₁ * ((Δ - 1) * D) := by
        have hstep1 : a₁ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤
            (a₁ - 1) * (a₁ * D₁ + a₂ * D₂) := by
          have : a₁ * (c₂ - 1) ≤ (a₁ - 1) * a₂ := by dsimp [Dw₂] at h2; omega
          nlinarith
        have hstep2 : (a₁ - 1) * (a₁ * D₁ + a₂ * D₂) ≤ (a₁ - 1) * (Δ * D) :=
          mul_le_mul_of_nonneg_left hrow1_le (by omega)
        nlinarith
      exact le_of_mul_le_mul_left hmul (by omega : (0 : ℤ) < a₁)
    push Not at h1 h2
    have hid : D * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) =
        Dw₁ * (a₁ * D₁ + a₂ * D₂) + Dw₂ * (c₁ * D₁ + c₂ * D₂) := by
      dsimp [D, Dw₁, Dw₂]; ring
    have hmul : D * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤ D * ((Dw₁ + Dw₂) * Δ) := by
      rw [hid]
      have h1' := mul_le_mul_of_nonneg_left hrow1_le h1
      have h2' := mul_le_mul_of_nonneg_left hrow2_le h2
      linarith
    have hle1 : (a₁ - 1) * D₁ + (c₂ - 1) * D₂ ≤ (Dw₁ + Dw₂) * Δ :=
      le_of_mul_le_mul_left hmul (by omega : (0 : ℤ) < D)
    have hprod_nonneg : 0 ≤ (c₁ - (a₁ - 1)) * ((c₂ - 1) - a₂) := by
      by_cases hc : c₁ ≤ a₁ - 1
      · by_cases ha : a₂ ≤ c₂ - 1
        · exfalso
          have hmul_ca : c₁ * a₂ ≤ (a₁ - 1) * (c₂ - 1) :=
            mul_le_mul hc ha ha₂_lo (by omega)
          have hD_ge : a₁ + c₂ - 1 ≤ D := by dsimp [D]; linarith
          omega
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · by_cases ha : a₂ ≤ c₂ - 1
        · exact mul_nonneg (by omega) (by omega)
        · exfalso
          have hmul_ca : a₁ * c₂ ≤ c₁ * a₂ :=
            mul_le_mul (by omega) (by omega) (by omega) (by omega)
          have hD_le : D ≤ 0 := by dsimp [D]; linarith
          omega
    have hDw_le : Dw₁ + Dw₂ ≤ D - 1 := by
      have hfac : D - (Dw₁ + Dw₂) = 1 + (c₁ - (a₁ - 1)) * ((c₂ - 1) - a₂) := by
        dsimp [D, Dw₁, Dw₂]; ring
      linarith
    have hstep : (Dw₁ + Dw₂) * Δ ≤ (D - 1) * Δ :=
      mul_le_mul_of_nonneg_right hDw_le (by omega)
    have hstep2 : (D - 1) * Δ ≤ (Δ - 1) * D := by nlinarith only [hD_lo, hD_hi]
    linarith

private lemma two_point_cover {Δ : ℕ} {a₁ c₁ a₂ c₂ a c : ℤ} {α β : ℝ}
    (hΔ : 1 ≤ Δ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha₁_lo : 1 ≤ a₁) (ha₁_hi : a₁ ≤ Δ) (hc₁_lo : 0 ≤ c₁)
    (ha₂_lo : 0 ≤ a₂) (hc₂_lo : 1 ≤ c₂) (hc₂_hi : c₂ ≤ Δ)
    (ha_lo : 0 ≤ a) (ha_hi : a ≤ Δ) (hc_lo : 0 ≤ c) (hc_hi : c ≤ Δ)
    (hdet12 : |a₁ * c₂ - c₁ * a₂| ≤ Δ)
    (hdet1 : |a * c₁ - c * a₁| ≤ Δ)
    (hdet2 : |a * c₂ - c * a₂| ≤ Δ)
    (hb1 : (a₁ : ℝ) * α + (c₁ : ℝ) * β ≤ (a₁ : ℝ) - 1)
    (hb2 : (a₂ : ℝ) * α + (c₂ : ℝ) * β ≤ (c₂ : ℝ) - 1) :
    (a : ℝ) * α + (c : ℝ) * β ≤ (Δ : ℝ) - 1 := by
  have ha₁_pos : (0 : ℝ) < a₁ := by exact_mod_cast (by omega : (0 : ℤ) < a₁)
  have hc₂_pos : (0 : ℝ) < c₂ := by exact_mod_cast (by omega : (0 : ℤ) < c₂)
  by_cases hcase1 : a₁ * c - c₁ * a ≤ 0
  · have hmul : (a₁ : ℝ) * ((a : ℝ) * α + (c : ℝ) * β) ≤ (a₁ : ℝ) * ((Δ : ℝ) - 1) := by
      have h1 : (a₁ : ℝ) * c ≤ (c₁ : ℝ) * a := by exact_mod_cast (by omega : a₁ * c ≤ c₁ * a)
      have ha_r : (0 : ℝ) ≤ a := by exact_mod_cast ha_lo
      have ha_le : (a : ℝ) ≤ Δ := by exact_mod_cast ha_hi
      have ha₁_le : (a₁ : ℝ) ≤ Δ := by exact_mod_cast ha₁_hi
      have ha₁_ge : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁_lo
      have h2 : (a₁ : ℝ) * ((a : ℝ) * α + (c : ℝ) * β) ≤
          (a : ℝ) * ((a₁ : ℝ) * α + (c₁ : ℝ) * β) := by nlinarith only [h1, hβ]
      have h3 : (a : ℝ) * ((a₁ : ℝ) * α + (c₁ : ℝ) * β) ≤ (a : ℝ) * ((a₁ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hb1 ha_r
      nlinarith only [h2, h3, ha_le, ha₁_le, ha₁_ge]
    exact le_of_mul_le_mul_left hmul ha₁_pos
  by_cases hcase2 : a * c₂ - c * a₂ ≤ 0
  · have hmul : (c₂ : ℝ) * ((a : ℝ) * α + (c : ℝ) * β) ≤ (c₂ : ℝ) * ((Δ : ℝ) - 1) := by
      have h1 : (a : ℝ) * c₂ ≤ (c : ℝ) * a₂ := by exact_mod_cast (by omega : a * c₂ ≤ c * a₂)
      have hc_r : (0 : ℝ) ≤ c := by exact_mod_cast hc_lo
      have hc_le : (c : ℝ) ≤ Δ := by exact_mod_cast hc_hi
      have hc₂_le : (c₂ : ℝ) ≤ Δ := by exact_mod_cast hc₂_hi
      have hc₂_ge : (1 : ℝ) ≤ c₂ := by exact_mod_cast hc₂_lo
      have h2 : (c₂ : ℝ) * ((a : ℝ) * α + (c : ℝ) * β) ≤
          (c : ℝ) * ((a₂ : ℝ) * α + (c₂ : ℝ) * β) := by nlinarith only [h1, hα]
      have h3 : (c : ℝ) * ((a₂ : ℝ) * α + (c₂ : ℝ) * β) ≤ (c : ℝ) * ((c₂ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hb2 hc_r
      nlinarith only [h2, h3, hc_le, hc₂_le, hc₂_ge]
    exact le_of_mul_le_mul_left hmul hc₂_pos
  push Not at hcase1 hcase2
  have ha_pos : 0 < a := by nlinarith
  have hD_pos : 0 < a₁ * c₂ - c₁ * a₂ := by
    have hmul : a * (c₁ * a₂) < a * (a₁ * c₂) := by nlinarith
    nlinarith
  have hD_hi : a₁ * c₂ - c₁ * a₂ ≤ Δ := (le_abs_self _).trans hdet12
  have hD1_hi : a * c₂ - c * a₂ ≤ Δ := (le_abs_self _).trans hdet2
  have hD2_hi : a₁ * c - c₁ * a ≤ Δ := by
    have : a₁ * c - c₁ * a = -(a * c₁ - c * a₁) := by ring
    linarith [neg_le_abs (a * c₁ - c * a₁)]
  have hint := farkas_det_bound (Δ := (Δ : ℤ)) ha₁_lo ha₁_hi hc₁_lo ha₂_lo hc₂_lo hc₂_hi
    ha_hi hc_hi (by omega) hD_hi (by omega) hD1_hi (by omega) hD2_hi
  have hint_r : ((a₁ : ℝ) - 1) * ((a : ℝ) * c₂ - (c : ℝ) * a₂) +
      ((c₂ : ℝ) - 1) * ((a₁ : ℝ) * c - (c₁ : ℝ) * a) ≤
      ((Δ : ℝ) - 1) * ((a₁ : ℝ) * c₂ - (c₁ : ℝ) * a₂) := by
    exact_mod_cast hint
  have hD_r_pos : (0 : ℝ) < (a₁ : ℝ) * c₂ - (c₁ : ℝ) * a₂ := by exact_mod_cast hD_pos
  have hD1_r_nn : (0 : ℝ) ≤ (a : ℝ) * c₂ - (c : ℝ) * a₂ := by exact_mod_cast hcase2.le
  have hD2_r_nn : (0 : ℝ) ≤ (a₁ : ℝ) * c - (c₁ : ℝ) * a := by exact_mod_cast hcase1.le
  have hid : ((a₁ : ℝ) * c₂ - (c₁ : ℝ) * a₂) * ((a : ℝ) * α + (c : ℝ) * β) =
      ((a : ℝ) * c₂ - (c : ℝ) * a₂) * ((a₁ : ℝ) * α + (c₁ : ℝ) * β) +
      ((a₁ : ℝ) * c - (c₁ : ℝ) * a) * ((a₂ : ℝ) * α + (c₂ : ℝ) * β) := by ring
  have hmul : ((a₁ : ℝ) * c₂ - (c₁ : ℝ) * a₂) * ((a : ℝ) * α + (c : ℝ) * β) ≤
      ((a₁ : ℝ) * c₂ - (c₁ : ℝ) * a₂) * ((Δ : ℝ) - 1) := by
    rw [hid]
    nlinarith
  exact le_of_mul_le_mul_left hmul hD_r_pos

/-! ### Part 2: 2D Unimodular Cone Descent & 2D Proximity Theorem -/

private def idot (u v : ℤ × ℤ) : ℤ := u.1 * v.1 + u.2 * v.2
private def det2 (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1
private def rdot (u : ℤ × ℤ) (p : ℝ × ℝ) : ℝ := (u.1 : ℝ) * p.1 + (u.2 : ℝ) * p.2

private lemma proximity_1d_vec {n Δ : ℕ} (hΔ : 2 ≤ Δ)
    (b : Fin n → ℤ × ℤ) (p : ℝ × ℝ)
    (hiso : ∀ w : ℤ × ℤ, (∀ j, 0 ≤ idot (b j) w ∧ (idot (b j) w : ℝ) < rdot (b j) p + 1) →
      w = (0, 0))
    (r : ℤ × ℤ) (hr_ne : r ≠ (0, 0))
    (hr_bd : ∀ j, 0 ≤ idot (b j) r ∧ idot (b j) r ≤ Δ)
    (t : ℝ) (ht : 0 ≤ t) (hp : p.1 = t * (r.1 : ℝ) ∧ p.2 = t * (r.2 : ℝ)) :
    ∀ j, rdot (b j) p ≤ (Δ : ℝ) - 1 := by
  have hdot : ∀ j, rdot (b j) p = t * (idot (b j) r : ℝ) := by
    intro j
    dsimp [rdot, idot]
    rw [hp.1, hp.2]
    push_cast
    ring
  have hnot : ¬ (∀ j, 0 ≤ idot (b j) r ∧ (idot (b j) r : ℝ) < rdot (b j) p + 1) :=
    fun h => hr_ne (hiso r h)
  push Not at hnot
  obtain ⟨j₁, hj₁⟩ := hnot
  have hj₁_le : rdot (b j₁) p + 1 ≤ (idot (b j₁) r : ℝ) := hj₁ (hr_bd j₁).1
  rw [hdot j₁] at hj₁_le
  have hr1_hi : idot (b j₁) r ≤ Δ := (hr_bd j₁).2
  have hr1_lo : 1 ≤ idot (b j₁) r := by
    have : (0 : ℝ) ≤ t * (idot (b j₁) r : ℝ) :=
      mul_nonneg ht (by exact_mod_cast (hr_bd j₁).1)
    have : (1 : ℝ) ≤ (idot (b j₁) r : ℝ) := by linarith
    exact_mod_cast this
  have ht_le : t ≤ ((Δ : ℝ) - 1) / (Δ : ℝ) := by
    have hr1_pos : (0 : ℝ) < (idot (b j₁) r : ℝ) := by exact_mod_cast (by omega : 0 < idot (b j₁) r)
    have hΔ_pos : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
    have hr1_le_r : (idot (b j₁) r : ℝ) ≤ Δ := by exact_mod_cast hr1_hi
    rw [le_div_iff₀ hΔ_pos]
    nlinarith
  intro j
  rw [hdot j]
  have hΔ_pos : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  have hbr_nn : (0 : ℝ) ≤ (idot (b j) r : ℝ) := by exact_mod_cast (hr_bd j).1
  have hbr_le : (idot (b j) r : ℝ) ≤ Δ := by exact_mod_cast (hr_bd j).2
  have h1 : t * (idot (b j) r : ℝ) ≤ (((Δ : ℝ) - 1) / (Δ : ℝ)) * (Δ : ℝ) := by
    have hΔ1_nn : (0 : ℝ) ≤ ((Δ : ℝ) - 1) / (Δ : ℝ) := by
      apply div_nonneg
      · have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
        linarith
      · exact hΔ_pos.le
    exact mul_le_mul ht_le hbr_le hbr_nn hΔ1_nn
  rwa [div_mul_cancel₀ _ hΔ_pos.ne'] at h1

private lemma unimodular_cone_descent {n Δ : ℕ} (b : Fin n → ℤ × ℤ) (p : ℝ × ℝ) :
    ∀ d : ℕ, 1 ≤ d →
    ∀ u v : ℤ × ℤ,
      det2 u v = (d : ℤ) →
      (∀ j, 0 ≤ idot (b j) u ∧ idot (b j) u ≤ Δ) →
      (∀ j, 0 ≤ idot (b j) v ∧ idot (b j) v ≤ Δ) →
      (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
        p.1 = s * (u.1 : ℝ) + t * (v.1 : ℝ) ∧ p.2 = s * (u.2 : ℝ) + t * (v.2 : ℝ)) →
      (∃ w : ℤ × ℤ, w ≠ (0, 0) ∧ (∀ j, 0 ≤ idot (b j) w ∧ idot (b j) w ≤ Δ) ∧
        ∃ t : ℝ, 0 ≤ t ∧ p.1 = t * (w.1 : ℝ) ∧ p.2 = t * (w.2 : ℝ)) ∨
      (∃ e₁ e₂ : ℤ × ℤ, det2 e₁ e₂ = 1 ∧
        (∀ j, 0 ≤ idot (b j) e₁ ∧ idot (b j) e₁ ≤ Δ) ∧
        (∀ j, 0 ≤ idot (b j) e₂ ∧ idot (b j) e₂ ≤ Δ) ∧
        ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
          p.1 = α * (e₁.1 : ℝ) + β * (e₂.1 : ℝ) ∧ p.2 = α * (e₁.2 : ℝ) + β * (e₂.2 : ℝ)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd u v hdet hu hv ⟨s, t, hs, ht, hp1, hp2⟩
    by_cases hd1 : d = 1
    · right
      refine ⟨u, v, ?_, hu, hv, s, t, hs, ht, hp1, hp2⟩
      rw [hdet, hd1]; rfl
    · have hD_ge2 : (2 : ℤ) ≤ (d : ℤ) := by omega
      set D : ℤ := (d : ℤ)
      have hD_pos : (0 : ℤ) < D := by omega
      -- Find z ∈ {(1,0), (0,1)} not in ℤ u + ℤ v
      have hex_z : ∃ z : ℤ × ℤ, ¬ (D ∣ det2 z v ∧ D ∣ det2 u z) := by
        by_contra hall
        push Not at hall
        have h1 := hall (1, 0)
        have h2 := hall (0, 1)
        have hv2 : D ∣ v.2 := by simpa [det2] using h1.1
        have hu2 : D ∣ u.2 := by
          have : D ∣ -u.2 := by simpa [det2] using h1.2
          exact dvd_neg.mp this
        have hv1 : D ∣ v.1 := by
          have : D ∣ -v.1 := by simpa [det2] using h2.1
          exact dvd_neg.mp this
        have hu1 : D ∣ u.1 := by simpa [det2] using h2.2
        obtain ⟨a, ha⟩ := hu1
        obtain ⟨c, hc⟩ := hv2
        obtain ⟨e, he⟩ := hu2
        obtain ⟨f, hf⟩ := hv1
        have hDsq : D * D ∣ D := by
          refine ⟨a * c - e * f, ?_⟩
          have : u.1 * v.2 - u.2 * v.1 = D := hdet
          rw [ha, hc, he, hf] at this
          linarith
        obtain ⟨k, hk⟩ := hDsq
        have hDk : D * k = 1 := by nlinarith
        have : D ≤ 1 := by
          have hk_pos : 1 ≤ k := by nlinarith
          nlinarith
        omega
      obtain ⟨z, hz⟩ := hex_z
      let q₁ := det2 z v / D
      let q₂ := det2 u z / D
      let A₀ := det2 z v % D
      let B₀ := det2 u z % D
      let w' : ℤ × ℤ := (z.1 - q₁ * u.1 - q₂ * v.1, z.2 - q₁ * u.2 - q₂ * v.2)
      have hA₀_lo : 0 ≤ A₀ := Int.emod_nonneg _ hD_pos.ne'
      have hA₀_hi : A₀ < D := Int.emod_lt_of_pos _ hD_pos
      have hB₀_lo : 0 ≤ B₀ := Int.emod_nonneg _ hD_pos.ne'
      have hB₀_hi : B₀ < D := Int.emod_lt_of_pos _ hD_pos
      have hAB_ne : A₀ ≠ 0 ∨ B₀ ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hz ⟨Int.dvd_of_emod_eq_zero hboth.1, Int.dvd_of_emod_eq_zero hboth.2⟩
      have hw'_comb : D * w'.1 = A₀ * u.1 + B₀ * v.1 ∧ D * w'.2 = A₀ * u.2 + B₀ * v.2 := by
        have hdiv1 : D * q₁ + A₀ = det2 z v := Int.mul_ediv_add_emod (det2 z v) D
        have hdiv2 : D * q₂ + B₀ = det2 u z := Int.mul_ediv_add_emod (det2 u z) D
        have hcr1 : D * z.1 = det2 z v * u.1 + det2 u z * v.1 := by
          rw [← hdet]; dsimp [det2]; ring
        have hcr2 : D * z.2 = det2 z v * u.2 + det2 u z * v.2 := by
          rw [← hdet]; dsimp [det2]; ring
        constructor
        · dsimp [w']
          calc D * (z.1 - q₁ * u.1 - q₂ * v.1)
              = D * z.1 - (D * q₁) * u.1 - (D * q₂) * v.1 := by ring
            _ = (det2 z v - D * q₁) * u.1 + (det2 u z - D * q₂) * v.1 := by rw [hcr1]; ring
            _ = A₀ * u.1 + B₀ * v.1 := by rw [← hdiv1, ← hdiv2]; ring
        · dsimp [w']
          calc D * (z.2 - q₁ * u.2 - q₂ * v.2)
              = D * z.2 - (D * q₁) * u.2 - (D * q₂) * v.2 := by ring
            _ = (det2 z v - D * q₁) * u.2 + (det2 u z - D * q₂) * v.2 := by rw [hcr2]; ring
            _ = A₀ * u.2 + B₀ * v.2 := by rw [← hdiv1, ← hdiv2]; ring
      -- Reflect w' across u + v if A₀ + B₀ > D
      have hex_w : ∃ (w : ℤ × ℤ) (A B : ℤ),
          0 ≤ A ∧ A < D ∧ 0 ≤ B ∧ B < D ∧ 0 < A + B ∧ A + B ≤ D ∧
          D * w.1 = A * u.1 + B * v.1 ∧ D * w.2 = A * u.2 + B * v.2 := by
        by_cases hle : A₀ + B₀ ≤ D
        · exact ⟨w', A₀, B₀, hA₀_lo, hA₀_hi, hB₀_lo, hB₀_hi, by omega, hle, hw'_comb.1, hw'_comb.2⟩
        · refine ⟨(u.1 + v.1 - w'.1, u.2 + v.2 - w'.2), D - A₀, D - B₀,
            by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
          · dsimp; linarith [hw'_comb.1]
          · dsimp; linarith [hw'_comb.2]
      obtain ⟨w, A, B, hA_lo, hA_hi, hB_lo, hB_hi, hAB_pos, hAB_le, hw1, hw2⟩ := hex_w
      have hw_bd : ∀ j, 0 ≤ idot (b j) w ∧ idot (b j) w ≤ Δ := by
        intro j
        have hlin : D * idot (b j) w = A * idot (b j) u + B * idot (b j) v := by
          dsimp [idot]
          calc D * ((b j).1 * w.1 + (b j).2 * w.2)
              = (b j).1 * (D * w.1) + (b j).2 * (D * w.2) := by ring
            _ = (b j).1 * (A * u.1 + B * v.1) + (b j).2 * (A * u.2 + B * v.2) := by rw [hw1, hw2]
            _ = A * ((b j).1 * u.1 + (b j).2 * u.2) + B * ((b j).1 * v.1 + (b j).2 * v.2) := by ring
        constructor
        · have : 0 ≤ D * idot (b j) w := by
            rw [hlin]
            exact add_nonneg (mul_nonneg hA_lo (hu j).1) (mul_nonneg hB_lo (hv j).1)
          nlinarith
        · have : D * idot (b j) w ≤ D * (Δ : ℤ) := by
            rw [hlin]
            have h1 := mul_le_mul_of_nonneg_left (hu j).2 hA_lo
            have h2 := mul_le_mul_of_nonneg_left (hv j).2 hB_lo
            nlinarith
          exact le_of_mul_le_mul_left this hD_pos
      have hdet_uw : det2 u w = B := by
        have : D * det2 u w = D * B := by
          calc D * det2 u w = u.1 * (D * w.2) - u.2 * (D * w.1) := by dsimp [det2]; ring
            _ = u.1 * (A * u.2 + B * v.2) - u.2 * (A * u.1 + B * v.1) := by rw [hw1, hw2]
            _ = B * (u.1 * v.2 - u.2 * v.1) := by ring
            _ = D * B := by rw [show u.1 * v.2 - u.2 * v.1 = D from hdet]; ring
        exact mul_left_cancel₀ hD_pos.ne' this
      have hdet_wv : det2 w v = A := by
        have : D * det2 w v = D * A := by
          calc D * det2 w v = (D * w.1) * v.2 - (D * w.2) * v.1 := by dsimp [det2]; ring
            _ = (A * u.1 + B * v.1) * v.2 - (A * u.2 + B * v.2) * v.1 := by rw [hw1, hw2]
            _ = A * (u.1 * v.2 - u.2 * v.1) := by ring
            _ = D * A := by rw [show u.1 * v.2 - u.2 * v.1 = D from hdet]; ring
        exact mul_left_cancel₀ hD_pos.ne' this
      have hw1_r : (D : ℝ) * (w.1 : ℝ) = (A : ℝ) * (u.1 : ℝ) + (B : ℝ) * (v.1 : ℝ) := by
        exact_mod_cast hw1
      have hw2_r : (D : ℝ) * (w.2 : ℝ) = (A : ℝ) * (u.2 : ℝ) + (B : ℝ) * (v.2 : ℝ) := by
        exact_mod_cast hw2
      have hD_r_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      by_cases hA0 : A = 0
      · have hB_pos : 0 < B := by omega
        have hB_r_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
        have hv1 : (v.1 : ℝ) = ((D : ℝ) / (B : ℝ)) * (w.1 : ℝ) := by
          rw [hA0, Int.cast_zero, zero_mul, zero_add] at hw1_r
          field_simp [hB_r_pos.ne']
          linarith
        have hv2 : (v.2 : ℝ) = ((D : ℝ) / (B : ℝ)) * (w.2 : ℝ) := by
          rw [hA0, Int.cast_zero, zero_mul, zero_add] at hw2_r
          field_simp [hB_r_pos.ne']
          linarith
        apply ih B.toNat (by omega) (by omega) u w (by rw [hdet_uw]; omega) hu hw_bd
        refine ⟨s, t * ((D : ℝ) / (B : ℝ)), hs, mul_nonneg ht (div_nonneg hD_r_pos.le hB_r_pos.le), ?_, ?_⟩
        · rw [hp1, hv1]; ring
        · rw [hp2, hv2]; ring
      by_cases hB0 : B = 0
      · have hA_pos : 0 < A := by omega
        have hA_r_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
        have hu1 : (u.1 : ℝ) = ((D : ℝ) / (A : ℝ)) * (w.1 : ℝ) := by
          rw [hB0, Int.cast_zero, zero_mul, add_zero] at hw1_r
          field_simp [hA_r_pos.ne']
          linarith
        have hu2 : (u.2 : ℝ) = ((D : ℝ) / (A : ℝ)) * (w.2 : ℝ) := by
          rw [hB0, Int.cast_zero, zero_mul, add_zero] at hw2_r
          field_simp [hA_r_pos.ne']
          linarith
        apply ih A.toNat (by omega) (by omega) w v (by rw [hdet_wv]; omega) hw_bd hv
        refine ⟨s * ((D : ℝ) / (A : ℝ)), t, mul_nonneg hs (div_nonneg hD_r_pos.le hA_r_pos.le), ht, ?_, ?_⟩
        · rw [hp1, hu1]; ring
        · rw [hp2, hu2]; ring
      · have hA_pos : 0 < A := by omega
        have hB_pos : 0 < B := by omega
        have hA_r_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
        have hB_r_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
        by_cases hcmp : t * (A : ℝ) ≤ s * (B : ℝ)
        · by_cases heq : t * (A : ℝ) = s * (B : ℝ)
          · left
            have hw_ne : w ≠ (0, 0) := by
              intro h0
              have : det2 u w = 0 := by rw [h0]; simp [det2]
              omega
            refine ⟨w, hw_ne, hw_bd, s * (D : ℝ) / (A : ℝ),
              div_nonneg (mul_nonneg hs hD_r_pos.le) hA_r_pos.le, ?_, ?_⟩
            · have : (A : ℝ) * p.1 = s * ((D : ℝ) * (w.1 : ℝ)) := by
                calc (A : ℝ) * p.1 = (A : ℝ) * (s * (u.1 : ℝ) + t * (v.1 : ℝ)) := by rw [hp1]
                  _ = s * ((A : ℝ) * (u.1 : ℝ)) + (t * (A : ℝ)) * (v.1 : ℝ) := by ring
                  _ = s * ((A : ℝ) * (u.1 : ℝ) + (B : ℝ) * (v.1 : ℝ)) := by rw [heq]; ring
                  _ = s * ((D : ℝ) * (w.1 : ℝ)) := by rw [← hw1_r]
              field_simp [hA_r_pos.ne']
              linarith
            · have : (A : ℝ) * p.2 = s * ((D : ℝ) * (w.2 : ℝ)) := by
                calc (A : ℝ) * p.2 = (A : ℝ) * (s * (u.2 : ℝ) + t * (v.2 : ℝ)) := by rw [hp2]
                  _ = s * ((A : ℝ) * (u.2 : ℝ)) + (t * (A : ℝ)) * (v.2 : ℝ) := by ring
                  _ = s * ((A : ℝ) * (u.2 : ℝ) + (B : ℝ) * (v.2 : ℝ)) := by rw [heq]; ring
                  _ = s * ((D : ℝ) * (w.2 : ℝ)) := by rw [← hw2_r]
              field_simp [hA_r_pos.ne']
              linarith
          · apply ih B.toNat (by omega) (by omega) u w (by rw [hdet_uw]; omega) hu hw_bd
            refine ⟨s - t * (A : ℝ) / (B : ℝ), t * (D : ℝ) / (B : ℝ), ?_,
              div_nonneg (mul_nonneg ht hD_r_pos.le) hB_r_pos.le, ?_, ?_⟩
            · rw [sub_nonneg, div_le_iff₀ hB_r_pos]; exact hcmp
            · rw [hp1]
              have h1 : (B : ℝ) * ((s - t * (A : ℝ) / (B : ℝ)) * (u.1 : ℝ) +
                  t * (D : ℝ) / (B : ℝ) * (w.1 : ℝ)) =
                  (B : ℝ) * (s * (u.1 : ℝ) + t * (v.1 : ℝ)) := by
                field_simp [hB_r_pos.ne']
                nlinarith [hw1_r]
              exact mul_left_cancel₀ hB_r_pos.ne' h1.symm
            · rw [hp2]
              have h2 : (B : ℝ) * ((s - t * (A : ℝ) / (B : ℝ)) * (u.2 : ℝ) +
                  t * (D : ℝ) / (B : ℝ) * (w.2 : ℝ)) =
                  (B : ℝ) * (s * (u.2 : ℝ) + t * (v.2 : ℝ)) := by
                field_simp [hB_r_pos.ne']
                nlinarith [hw2_r]
              exact mul_left_cancel₀ hB_r_pos.ne' h2.symm
        · push Not at hcmp
          apply ih A.toNat (by omega) (by omega) w v (by rw [hdet_wv]; omega) hw_bd hv
          refine ⟨s * (D : ℝ) / (A : ℝ), t - s * (B : ℝ) / (A : ℝ),
            div_nonneg (mul_nonneg hs hD_r_pos.le) hA_r_pos.le, ?_, ?_, ?_⟩
          · rw [sub_nonneg, div_le_iff₀ hA_r_pos]; exact hcmp.le
          · rw [hp1]
            have h1 : (A : ℝ) * (s * (D : ℝ) / (A : ℝ) * (w.1 : ℝ) +
                (t - s * (B : ℝ) / (A : ℝ)) * (v.1 : ℝ)) =
                (A : ℝ) * (s * (u.1 : ℝ) + t * (v.1 : ℝ)) := by
              field_simp [hA_r_pos.ne']
              nlinarith [hw1_r]
            exact mul_left_cancel₀ hA_r_pos.ne' h1.symm
          · rw [hp2]
            have h2 : (A : ℝ) * (s * (D : ℝ) / (A : ℝ) * (w.2 : ℝ) +
                (t - s * (B : ℝ) / (A : ℝ)) * (v.2 : ℝ)) =
                (A : ℝ) * (s * (u.2 : ℝ) + t * (v.2 : ℝ)) := by
              field_simp [hA_r_pos.ne']
              nlinarith [hw2_r]
            exact mul_left_cancel₀ hA_r_pos.ne' h2.symm

private lemma proximity_2d {n Δ : ℕ} (hΔ : 2 ≤ Δ)
    (b : Fin n → ℤ × ℤ)
    (hdet : ∀ j k, |det2 (b j) (b k)| ≤ Δ)
    (hrank : ∃ j k, det2 (b j) (b k) ≠ 0)
    (p : ℝ × ℝ)
    (hnonneg : ∀ j, 0 ≤ rdot (b j) p)
    (hiso : ∀ w : ℤ × ℤ, (∀ j, 0 ≤ idot (b j) w ∧ (idot (b j) w : ℝ) < rdot (b j) p + 1) →
      w = (0, 0)) :
    ∀ j, rdot (b j) p ≤ (Δ : ℝ) - 1 := by
  by_cases hp0 : p = (0, 0)
  · intro j
    rw [hp0]
    simp only [rdot, mul_zero, add_zero]
    have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  by_cases hbdry : ∃ j₀, b j₀ ≠ (0, 0) ∧ rdot (b j₀) p = 0
  · obtain ⟨j₀, hbj₀_ne, hdot0⟩ := hbdry
    let r₀ : ℤ × ℤ := (-(b j₀).2, (b j₀).1)
    have hr₀_ne : r₀ ≠ (0, 0) := by
      intro h
      apply hbj₀_ne
      ext
      · exact congrArg Prod.snd h
      · have := congrArg Prod.fst h; dsimp [r₀] at this; omega
    have hex_t : ∃ t : ℝ, p.1 = t * (r₀.1 : ℝ) ∧ p.2 = t * (r₀.2 : ℝ) := by
      by_cases h1 : (b j₀).1 ≠ 0
      · have h1r : ((b j₀).1 : ℝ) ≠ 0 := by exact_mod_cast h1
        refine ⟨p.2 / ((b j₀).1 : ℝ), ?_, ?_⟩
        · dsimp [r₀, rdot] at hdot0 ⊢
          push_cast
          field_simp [h1r]
          linarith
        · dsimp [r₀]
          field_simp [h1r]
      · push Not at h1
        have h2 : (b j₀).2 ≠ 0 := by
          intro h2; exact hbj₀_ne (Prod.ext h1 h2)
        have h2r : ((b j₀).2 : ℝ) ≠ 0 := by exact_mod_cast h2
        refine ⟨-p.1 / ((b j₀).2 : ℝ), ?_, ?_⟩
        · dsimp [r₀]
          push_cast
          field_simp [h2r]
        · dsimp [r₀, rdot] at hdot0 ⊢
          rw [h1, Int.cast_zero, zero_mul, zero_add] at hdot0
          have hp2 : p.2 = 0 := (mul_eq_zero.mp hdot0).resolve_left h2r
          rw [h1, Int.cast_zero, mul_zero, hp2]
    obtain ⟨t₀, ht1, ht2⟩ := hex_t
    have hr_sgn : ∃ (r : ℤ × ℤ) (t : ℝ), r ≠ (0, 0) ∧ 0 < t ∧
        (∀ j, |idot (b j) r| ≤ Δ) ∧ p.1 = t * (r.1 : ℝ) ∧ p.2 = t * (r.2 : ℝ) := by
      have ht_ne : t₀ ≠ 0 := by
        intro h
        apply hp0
        ext <;> simp [ht1, ht2, h]
      by_cases ht_pos : 0 < t₀
      · refine ⟨r₀, t₀, hr₀_ne, ht_pos, fun j => ?_, ht1, ht2⟩
        have : idot (b j) r₀ = -det2 (b j) (b j₀) := by dsimp [idot, det2, r₀]; ring
        rw [this, abs_neg]; exact hdet j j₀
      · refine ⟨(-r₀.1, -r₀.2), -t₀, ?_, by linarith [lt_of_le_of_ne (le_of_not_gt ht_pos) ht_ne],
          fun j => ?_, ?_, ?_⟩
        · intro h
          apply hr₀_ne
          ext
          · have := congrArg Prod.fst h; dsimp at this; omega
          · have := congrArg Prod.snd h; dsimp at this; omega
        · have : idot (b j) (-r₀.1, -r₀.2) = det2 (b j) (b j₀) := by
            dsimp [idot, det2, r₀]; ring
          rw [this]; exact hdet j j₀
        · rw [ht1]; push_cast; ring
        · rw [ht2]; push_cast; ring
    obtain ⟨r, t, hr_ne, ht_pos, hr_abs, hp1, hp2⟩ := hr_sgn
    apply proximity_1d_vec hΔ b p hiso r hr_ne _ t ht_pos.le ⟨hp1, hp2⟩
    intro j
    have hdot_j : rdot (b j) p = t * (idot (b j) r : ℝ) := by
      dsimp [rdot, idot]; rw [hp1, hp2]; push_cast; ring
    have hnn_r : (0 : ℝ) ≤ (idot (b j) r : ℝ) := by
      have := hnonneg j
      rw [hdot_j] at this
      nlinarith
    exact ⟨by exact_mod_cast hnn_r, (le_abs_self _).trans (hr_abs j)⟩
  · -- Strictly interior case: ∀ j, b j ≠ (0, 0) → 0 < rdot (b j) p
    push Not at hbdry
    have hstrict : ∀ j, b j ≠ (0, 0) → 0 < rdot (b j) p := fun j hj =>
      lt_of_le_of_ne (hnonneg j) (Ne.symm (hbdry j hj))
    let S : Finset (Fin n) := Finset.univ.filter (fun j => b j ≠ (0, 0))
    have hS_ne : S.Nonempty := by
      obtain ⟨j, k, hjk⟩ := hrank
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
      intro h0
      rw [h0] at hjk
      simp [det2] at hjk
    let μ : Fin n → ℝ := fun j =>
      (-((b j).1 : ℝ) * p.2 + ((b j).2 : ℝ) * p.1) / rdot (b j) p
    obtain ⟨j₁, hj₁_mem, hj₁_max⟩ := Finset.exists_max_image S μ hS_ne
    obtain ⟨j₂, hj₂_mem, hj₂_min⟩ := Finset.exists_min_image S μ hS_ne
    have hnorm_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact hp0 (Prod.ext h1 h2)
    have hdet_μ : ∀ j k, j ∈ S → k ∈ S →
        (det2 (b j) (b k) : ℝ) * (p.1 ^ 2 + p.2 ^ 2) =
        rdot (b j) p * rdot (b k) p * (μ k - μ j) := by
      intro j k hj hk
      have hjp : 0 < rdot (b j) p := hstrict j (Finset.mem_filter.mp hj).2
      have hkp : 0 < rdot (b k) p := hstrict k (Finset.mem_filter.mp hk).2
      dsimp [μ, det2]
      have hmul : rdot (b j) p * rdot (b k) p *
          ((-((b k).1 : ℝ) * p.2 + ((b k).2 : ℝ) * p.1) / rdot (b k) p -
           (-((b j).1 : ℝ) * p.2 + ((b j).2 : ℝ) * p.1) / rdot (b j) p) =
          rdot (b j) p * (-((b k).1 : ℝ) * p.2 + ((b k).2 : ℝ) * p.1) -
          rdot (b k) p * (-((b j).1 : ℝ) * p.2 + ((b j).2 : ℝ) * p.1) := by
        field_simp [hjp.ne', hkp.ne']
      rw [hmul]
      dsimp [rdot]
      push_cast
      ring
    let r₁ : ℤ × ℤ := ((b j₁).2, -(b j₁).1)
    let r₂ : ℤ × ℤ := (-(b j₂).2, (b j₂).1)
    have hr₁_bd : ∀ j, 0 ≤ idot (b j) r₁ ∧ idot (b j) r₁ ≤ Δ := by
      intro j
      have hid : idot (b j) r₁ = det2 (b j) (b j₁) := by dsimp [idot, det2, r₁]; ring
      rw [hid]
      refine ⟨?_, (le_abs_self _).trans (hdet j j₁)⟩
      by_cases hj : b j = (0, 0)
      · rw [hj]; simp [det2]
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hjp := hstrict j hj
        have hj₁p := hstrict j₁ (Finset.mem_filter.mp hj₁_mem).2
        have hμ := hj₁_max j hjS
        have heq := hdet_μ j j₁ hjS hj₁_mem
        have hprod : 0 ≤ (det2 (b j) (b j₁) : ℝ) * (p.1 ^ 2 + p.2 ^ 2) := by
          rw [heq]; exact mul_nonneg (mul_nonneg hjp.le hj₁p.le) (sub_nonneg.mpr hμ)
        have hnn : (0 : ℝ) ≤ (det2 (b j) (b j₁) : ℝ) :=
          nonneg_of_mul_nonneg_left hprod hnorm_pos
        exact_mod_cast hnn
    have hr₂_bd : ∀ j, 0 ≤ idot (b j) r₂ ∧ idot (b j) r₂ ≤ Δ := by
      intro j
      have hid : idot (b j) r₂ = det2 (b j₂) (b j) := by dsimp [idot, det2, r₂]; ring
      rw [hid]
      refine ⟨?_, (le_abs_self _).trans (hdet j₂ j)⟩
      by_cases hj : b j = (0, 0)
      · rw [hj]; simp [det2]
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hjp := hstrict j hj
        have hj₂p := hstrict j₂ (Finset.mem_filter.mp hj₂_mem).2
        have hμ := hj₂_min j hjS
        have heq := hdet_μ j₂ j hj₂_mem hjS
        have hprod : 0 ≤ (det2 (b j₂) (b j) : ℝ) * (p.1 ^ 2 + p.2 ^ 2) := by
          rw [heq]; exact mul_nonneg (mul_nonneg hj₂p.le hjp.le) (sub_nonneg.mpr hμ)
        have hnn : (0 : ℝ) ≤ (det2 (b j₂) (b j) : ℝ) :=
          nonneg_of_mul_nonneg_left hprod hnorm_pos
        exact_mod_cast hnn
    have hdet_r : det2 r₁ r₂ = det2 (b j₂) (b j₁) := by dsimp [det2, r₁, r₂]; ring
    have hdet_r_pos : 0 < det2 r₁ r₂ := by
      rw [hdet_r]
      have hμ_lt : μ j₂ < μ j₁ := by
        obtain ⟨j, k, hjk⟩ := hrank
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h0 => by
          rw [h0] at hjk; simp [det2] at hjk⟩
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun h0 => by
          rw [h0] at hjk; simp [det2] at hjk⟩
        have heq := hdet_μ j k hjS hkS
        have hne : μ j ≠ μ k := by
          intro h; rw [h, sub_self, mul_zero] at heq
          have : (det2 (b j) (b k) : ℝ) = 0 := (mul_eq_zero.mp heq).resolve_right hnorm_pos.ne'
          exact hjk (by exact_mod_cast this)
        have h1 := hj₂_min j hjS
        have h2 := hj₁_max j hjS
        have h3 := hj₂_min k hkS
        have h4 := hj₁_max k hkS
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith
      have hj₁p := hstrict j₁ (Finset.mem_filter.mp hj₁_mem).2
      have hj₂p := hstrict j₂ (Finset.mem_filter.mp hj₂_mem).2
      have heq := hdet_μ j₂ j₁ hj₂_mem hj₁_mem
      have hprod : 0 < (det2 (b j₂) (b j₁) : ℝ) * (p.1 ^ 2 + p.2 ^ 2) := by
        rw [heq]; exact mul_pos (mul_pos hj₂p hj₁p) (sub_pos.mpr hμ_lt)
      have hpos : (0 : ℝ) < (det2 (b j₂) (b j₁) : ℝ) :=
        pos_of_mul_pos_left hprod hnorm_pos.le
      exact_mod_cast hpos
    have hp_cone : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
        p.1 = s * (r₁.1 : ℝ) + t * (r₂.1 : ℝ) ∧ p.2 = s * (r₁.2 : ℝ) + t * (r₂.2 : ℝ) := by
      have hj₁p := hstrict j₁ (Finset.mem_filter.mp hj₁_mem).2
      have hj₂p := hstrict j₂ (Finset.mem_filter.mp hj₂_mem).2
      have hDr_pos : (0 : ℝ) < (det2 r₁ r₂ : ℝ) := by exact_mod_cast hdet_r_pos
      refine ⟨rdot (b j₂) p / (det2 r₁ r₂ : ℝ), rdot (b j₁) p / (det2 r₁ r₂ : ℝ),
        div_nonneg hj₂p.le hDr_pos.le, div_nonneg hj₁p.le hDr_pos.le, ?_, ?_⟩
      · have hmul : (det2 r₁ r₂ : ℝ) * p.1 =
            rdot (b j₂) p * (r₁.1 : ℝ) + rdot (b j₁) p * (r₂.1 : ℝ) := by
          rw [hdet_r]; dsimp [rdot, det2, r₁, r₂]; push_cast; ring
        have : (det2 r₁ r₂ : ℝ) * (rdot (b j₂) p / (det2 r₁ r₂ : ℝ) * (r₁.1 : ℝ) +
            rdot (b j₁) p / (det2 r₁ r₂ : ℝ) * (r₂.1 : ℝ)) = (det2 r₁ r₂ : ℝ) * p.1 := by
          rw [hmul]; field_simp [hDr_pos.ne']
        exact (mul_left_cancel₀ hDr_pos.ne' this).symm
      · have hmul : (det2 r₁ r₂ : ℝ) * p.2 =
            rdot (b j₂) p * (r₁.2 : ℝ) + rdot (b j₁) p * (r₂.2 : ℝ) := by
          rw [hdet_r]; dsimp [rdot, det2, r₁, r₂]; push_cast; ring
        have : (det2 r₁ r₂ : ℝ) * (rdot (b j₂) p / (det2 r₁ r₂ : ℝ) * (r₁.2 : ℝ) +
            rdot (b j₁) p / (det2 r₁ r₂ : ℝ) * (r₂.2 : ℝ)) = (det2 r₁ r₂ : ℝ) * p.2 := by
          rw [hmul]; field_simp [hDr_pos.ne']
        exact (mul_left_cancel₀ hDr_pos.ne' this).symm
    rcases unimodular_cone_descent b p (det2 r₁ r₂).toNat (by omega) r₁ r₂ (by omega)
        hr₁_bd hr₂_bd hp_cone with
      ⟨w, hw_ne, hw_bd, t, ht, hp1, hp2⟩ |
      ⟨e₁, e₂, he_det, he₁_bd, he₂_bd, α, β, hα, hβ, hp1, hp2⟩
    · exact proximity_1d_vec hΔ b p hiso w hw_ne hw_bd t ht ⟨hp1, hp2⟩
    · -- Apply 2-point covering lemma with e₁ and e₂!
      let a : Fin n → ℤ := fun j => idot (b j) e₁
      let c : Fin n → ℤ := fun j => idot (b j) e₂
      have hdot_ac : ∀ j, rdot (b j) p = (a j : ℝ) * α + (c j : ℝ) * β := by
        intro j; dsimp [rdot, a, c, idot]; rw [hp1, hp2]; push_cast; ring
      have hdet_ac : ∀ j k, |a j * c k - c j * a k| ≤ Δ := by
        intro j k
        have hid : a j * c k - c j * a k = det2 (b j) (b k) * det2 e₁ e₂ := by
          dsimp [a, c, idot, det2]; ring
        rw [hid, he_det, mul_one]
        exact hdet j k
      have he₁_ne : e₁ ≠ (0, 0) := by
        intro h0; rw [h0] at he_det; simp [det2] at he_det
      have he₂_ne : e₂ ≠ (0, 0) := by
        intro h0; rw [h0] at he_det; simp [det2] at he_det
      have hblock1 : ∃ j₁, (a j₁ : ℝ) * α + (c j₁ : ℝ) * β ≤ (a j₁ : ℝ) - 1 := by
        have hnot : ¬ (∀ j, 0 ≤ idot (b j) e₁ ∧ (idot (b j) e₁ : ℝ) < rdot (b j) p + 1) :=
          fun h => he₁_ne (hiso e₁ h)
        push Not at hnot
        obtain ⟨j₁, hj₁⟩ := hnot
        have := hj₁ (he₁_bd j₁).1
        rw [hdot_ac j₁] at this
        exact ⟨j₁, by dsimp [a]; linarith⟩
      have hblock2 : ∃ j₂, (a j₂ : ℝ) * α + (c j₂ : ℝ) * β ≤ (c j₂ : ℝ) - 1 := by
        have hnot : ¬ (∀ j, 0 ≤ idot (b j) e₂ ∧ (idot (b j) e₂ : ℝ) < rdot (b j) p + 1) :=
          fun h => he₂_ne (hiso e₂ h)
        push Not at hnot
        obtain ⟨j₂, hj₂⟩ := hnot
        have := hj₂ (he₂_bd j₂).1
        rw [hdot_ac j₂] at this
        exact ⟨j₂, by dsimp [c]; linarith⟩
      obtain ⟨k₁, hk₁⟩ := hblock1
      obtain ⟨k₂, hk₂⟩ := hblock2
      have ha₁_lo : 1 ≤ a k₁ := by
        have hnn : (0 : ℝ) ≤ (a k₁ : ℝ) * α + (c k₁ : ℝ) * β := by
          rw [← hdot_ac k₁]; exact hnonneg k₁
        have : (1 : ℝ) ≤ (a k₁ : ℝ) := by linarith
        exact_mod_cast this
      have hc₂_lo : 1 ≤ c k₂ := by
        have hnn : (0 : ℝ) ≤ (a k₂ : ℝ) * α + (c k₂ : ℝ) * β := by
          rw [← hdot_ac k₂]; exact hnonneg k₂
        have : (1 : ℝ) ≤ (c k₂ : ℝ) := by linarith
        exact_mod_cast this
      intro j
      rw [hdot_ac j]
      exact two_point_cover (by omega : 1 ≤ Δ) hα hβ
        ha₁_lo (he₁_bd k₁).2 (he₂_bd k₁).1
        (he₁_bd k₂).1 hc₂_lo (he₂_bd k₂).2
        (he₁_bd j).1 (he₁_bd j).2 (he₂_bd j).1 (he₂_bd j).2
        (hdet_ac k₁ k₂) (hdet_ac j k₁) (hdet_ac j k₂) hk₁ hk₂

/-! ### Part 3: Sign-reflection reduction and minor existence -/

private lemma exists_nonzero_minor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hg : Finset.univ.gcd (minor A) = 1) :
    ∃ e : Fin m → Fin n, minor A e ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : Finset.univ.gcd (minor A) = 0 := by
    rw [Finset.gcd_eq_zero_iff]
    intro e _
    exact hall e
  rw [h0] at hg
  exact zero_ne_one hg

private lemma minor_ne_zero_inj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {e : Fin m → Fin n} (he : minor A e ≠ 0) : Function.Injective e := by
  intro i₁ i₂ h
  by_contra hne
  apply he
  exact Matrix.det_zero_of_column_eq hne (fun r => by simp [Matrix.submatrix, h])

private lemma reduce_nonneg {m n Δ : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hg : Finset.univ.gcd (minor A) = 1)
    (hb : ∀ e, |minor A e| ≤ Δ)
    (y : Fin n → ℝ) (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0)
    (hiso : ∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
      (∀ j, ⌊min 0 (y j)⌋ ≤ w j ∧ w j ≤ ⌈max 0 (y j)⌉) → w = 0) :
    ∃ (A' : Matrix (Fin m) (Fin n) ℤ) (y' : Fin n → ℝ),
      Finset.univ.gcd (minor A') = 1 ∧
      (∀ e, |minor A' e| ≤ Δ) ∧
      (∀ j, 0 ≤ y' j) ∧
      (∀ j, |y j| = y' j) ∧
      (∀ i, ∑ j, (A' i j : ℝ) * y' j = 0) ∧
      (∀ w : Fin n → ℤ, (∀ i, ∑ j, A' i j * w j = 0) →
        (∀ j, 0 ≤ w j ∧ (w j : ℝ) < y' j + 1) → w = 0) := by
  let s : Fin n → ℤ := fun j => if 0 ≤ y j then 1 else -1
  have hs_sq : ∀ j, s j * s j = 1 := by
    intro j; dsimp [s]; split_ifs <;> norm_num
  have hs_abs : ∀ j, |s j| = 1 := by
    intro j; dsimp [s]; split_ifs <;> norm_num
  let A' : Matrix (Fin m) (Fin n) ℤ := fun i j => A i j * s j
  let y' : Fin n → ℝ := fun j => (s j : ℝ) * y j
  have hminor : ∀ e, |minor A' e| = |minor A e| := by
    intro e
    have hmul : A'.submatrix id e = (A.submatrix id e) * Matrix.diagonal (fun k => s (e k)) := by
      ext i k; simp [Matrix.mul_diagonal]; rfl
    have hdet : minor A' e = minor A e * ∏ k, s (e k) := by
      dsimp [minor]; rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
    rw [hdet, abs_mul]
    have hprod : |∏ k : Fin m, s (e k)| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun k _ => hs_abs (e k))
    rw [hprod, mul_one]
  refine ⟨A', y', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdvd1 : Finset.univ.gcd (minor A') ∣ 1 := by
      rw [← hg]
      apply Finset.dvd_gcd
      intro e _
      rcases abs_eq_abs.mp (hminor e) with h | h
      · rw [← h]; exact Finset.gcd_dvd (Finset.mem_univ e)
      · rw [show minor A e = -minor A' e by omega]
        exact dvd_neg.mpr (Finset.gcd_dvd (Finset.mem_univ e))
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1) with h | h
    · exact h
    · exfalso
      have hnorm := Finset.normalize_gcd (s := Finset.univ) (f := minor A')
      rw [h] at hnorm
      change (1 : ℤ) = -1 at hnorm
      omega
  · intro e; rw [hminor e]; exact hb e
  · intro j; dsimp [y', s]; split_ifs with h
    · simp only [Int.cast_one, one_mul]; exact h
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]; linarith
  · intro j; dsimp [y', s]; split_ifs with h
    · rw [abs_of_nonneg h]; simp
    · push Not at h; rw [abs_of_neg h]; simp
  · intro i
    have : ∀ j, (A' i j : ℝ) * y' j = (A i j : ℝ) * y j := by
      intro j
      dsimp [A', y']
      have hsr : (s j : ℝ) * (s j : ℝ) = 1 := by exact_mod_cast hs_sq j
      push_cast
      calc (A i j : ℝ) * (s j : ℝ) * ((s j : ℝ) * y j)
          = (A i j : ℝ) * ((s j : ℝ) * (s j : ℝ)) * y j := by ring
        _ = (A i j : ℝ) * y j := by rw [hsr, mul_one]
    simp_rw [this]
    exact hy i
  · intro w hw hbox
    let w₀ : Fin n → ℤ := fun j => s j * w j
    have hw₀_ker : ∀ i, ∑ j, (A i j : ℝ) * (w₀ j : ℝ) = 0 := by
      intro i
      have hi : ∑ j, (A' i j : ℝ) * (w j : ℝ) = 0 := by exact_mod_cast hw i
      have : ∀ j, (A i j : ℝ) * (w₀ j : ℝ) = (A' i j : ℝ) * (w j : ℝ) := by
        intro j; dsimp [A', w₀]; push_cast; ring
      simp_rw [this]; exact hi
    have hw₀_box : ∀ j, ⌊min 0 (y j)⌋ ≤ w₀ j ∧ w₀ j ≤ ⌈max 0 (y j)⌉ := by
      intro j
      have hbj := hbox j
      dsimp [w₀, y', s] at hbj ⊢
      split_ifs at hbj ⊢ with h
      · rw [min_eq_left h, max_eq_right h, Int.floor_zero]
        simp only [one_mul, Int.cast_one] at hbj ⊢
        exact ⟨hbj.1, le_ceil_iff_lt_add_one.mpr hbj.2⟩
      · push Not at h
        rw [min_eq_right h.le, max_eq_left h.le, Int.ceil_zero]
        simp only [neg_one_mul, Int.cast_neg, Int.cast_one] at hbj ⊢
        constructor
        · by_contra hlt
          push Not at hlt
          have h1 : -w j + 1 ≤ ⌊y j⌋ := by omega
          have h2 : ((-w j + 1 : ℤ) : ℝ) ≤ (⌊y j⌋ : ℝ) := by exact_mod_cast h1
          have h3 : (⌊y j⌋ : ℝ) ≤ y j := Int.floor_le (y j)
          push_cast at h2
          linarith [hbj.2, h2, h3]
        · omega
    have hw₀_zero := hiso w₀ hw₀_ker hw₀_box
    funext j
    have hj : s j * w j = 0 := congrFun hw₀_zero j
    have hmul : s j * (s j * w j) = 0 := by rw [hj, mul_zero]
    rw [← mul_assoc, hs_sq j, one_mul] at hmul
    exact hmul

/-! ### Part 4: Case `n = m` -/

private lemma case_eq {m Δ : ℕ} (hΔ : 2 ≤ Δ)
    (A : Matrix (Fin m) (Fin m) ℤ)
    (hg : Finset.univ.gcd (minor A) = 1)
    (y : Fin m → ℝ) (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0) :
    ∀ j, y j ≤ (Δ : ℝ) - 1 := by
  obtain ⟨e, he⟩ := exists_nonzero_minor A hg
  have he_bij : Function.Bijective e := Finite.injective_iff_bijective.mp (minor_ne_zero_inj he)
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective e he_bij
  have hdetA : A.det ≠ 0 := by
    intro h0
    apply he
    have hsub : A.submatrix id e = A.submatrix id σ := rfl
    dsimp [minor]
    rw [hsub, Matrix.det_permute', h0, mul_zero]
  let A_ℝ : Matrix (Fin m) (Fin m) ℝ := A.map (Int.castRingHom ℝ)
  have hdetR : A_ℝ.det ≠ 0 := by
    have : A_ℝ.det = (A.det : ℝ) := by
      simpa [A_ℝ] using ((Int.castRingHom ℝ).map_det A).symm
    rw [this]; exact_mod_cast hdetA
  have hy_vec : A_ℝ *ᵥ y = 0 := by
    ext i; simp [A_ℝ, Matrix.mulVec, dotProduct, hy i]
  have hy0 : y = 0 := by
    have h1 := congrArg (A_ℝ.adjugate *ᵥ ·) hy_vec
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_left hdetR
  intro j
  rw [hy0, Pi.zero_apply]
  have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  linarith

/-! ### Part 5: Case `n = m + 1` -/

private lemma case_plus_one {m Δ : ℕ} (hΔ : 2 ≤ Δ)
    (A : Matrix (Fin m) (Fin (m + 1)) ℤ)
    (hg : Finset.univ.gcd (minor A) = 1)
    (hb : ∀ e, |minor A e| ≤ Δ)
    (y : Fin (m + 1) → ℝ)
    (hy_nn : ∀ j, 0 ≤ y j)
    (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0)
    (hiso : ∀ w : Fin (m + 1) → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
      (∀ j, 0 ≤ w j ∧ (w j : ℝ) < y j + 1) → w = 0) :
    ∀ j, y j ≤ (Δ : ℝ) - 1 := by
  let v : Fin (m + 1) → ℤ := fun j => (-1 : ℤ) ^ (j : ℕ) * minor A j.succAbove
  have hv_ker : ∀ i, ∑ j, A i j * v j = 0 := by
    intro i
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := A.submatrix (Fin.cons i id) id
    have hdet0 : M.det = 0 :=
      Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm
        (by ext j; simp [M, Matrix.submatrix_apply])
    rw [Matrix.det_succ_row_zero] at hdet0
    have hsum : ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) * M 0 j *
        (M.submatrix Fin.succ j.succAbove).det = ∑ j, A i j * v j := by
      apply Finset.sum_congr rfl
      intro j _
      have hsub : M.submatrix Fin.succ j.succAbove = A.submatrix id j.succAbove := by
        ext r c; simp [M, Matrix.submatrix_apply]
      rw [hsub]
      dsimp [M, v, minor]
      rw [Fin.cons_zero]
      ring
    rw [← hsum]; exact hdet0
  have hv_bd : ∀ j, |v j| ≤ Δ := by
    intro j
    dsimp [v]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hb j.succAbove
  obtain ⟨e, he⟩ := exists_nonzero_minor A hg
  have he_inj := minor_ne_zero_inj he
  have hcompl : (Finset.univ \ Finset.univ.image e).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j₀, hj₀_mem⟩ := hcompl
  have hj₀_not : ∀ k : Fin m, e k ≠ j₀ := by
    intro k hk
    have := (Finset.mem_sdiff.mp hj₀_mem).2
    exact this (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  have hj₀_minor : minor A j₀.succAbove ≠ 0 := by
    -- e factors through j₀.succAbove via a bijection σ : Fin m ≃ Fin m
    have hrange : ∀ k : Fin m, ∃ r : Fin m, j₀.succAbove r = e k := by
      intro k
      exact Fin.exists_succAbove_eq (hj₀_not k)
    choose σ hσ using hrange
    have hσ_inj : Function.Injective σ := by
      intro k₁ k₂ h
      apply he_inj
      rw [← hσ k₁, ← hσ k₂, h]
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
    have hsub : A.submatrix id e = (A.submatrix id j₀.succAbove).submatrix id π := by
      ext r c; simp [π, hσ c, Matrix.submatrix_apply]
    intro h0
    apply he
    dsimp [minor] at h0 ⊢
    rw [hsub, Matrix.det_permute', h0, mul_zero]
  have hvj₀_ne : v j₀ ≠ 0 := by
    dsimp [v]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hj₀_minor
  -- Express y = t • v using invertibility of A.submatrix id j₀.succAbove
  let t₀ : ℝ := y j₀ / (v j₀ : ℝ)
  have hy_eq : ∀ j, y j = t₀ * (v j : ℝ) := by
    let d : Fin (m + 1) → ℝ := fun j => y j - t₀ * (v j : ℝ)
    have hd_j₀ : d j₀ = 0 := by
      dsimp [d, t₀]
      have hne : (v j₀ : ℝ) ≠ 0 := by exact_mod_cast hvj₀_ne
      field_simp [hne]
      ring
    have hd_ker : ∀ i, ∑ j, (A i j : ℝ) * d j = 0 := by
      intro i
      have hv_r : ∑ j, (A i j : ℝ) * (v j : ℝ) = 0 := by exact_mod_cast hv_ker i
      calc ∑ j, (A i j : ℝ) * (y j - t₀ * (v j : ℝ))
          = (∑ j, (A i j : ℝ) * y j) - t₀ * ∑ j, (A i j : ℝ) * (v j : ℝ) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [hy i, hv_r, mul_zero, sub_zero]
    let B : Matrix (Fin m) (Fin m) ℝ := (A.submatrix id j₀.succAbove).map (Int.castRingHom ℝ)
    have hB_det : B.det ≠ 0 := by
      have : B.det = (minor A j₀.succAbove : ℝ) := by
        simpa [B, minor] using ((Int.castRingHom ℝ).map_det (A.submatrix id j₀.succAbove)).symm
      rw [this]; exact_mod_cast hj₀_minor
    have hB_mul : B *ᵥ (d ∘ j₀.succAbove) = 0 := by
      ext i
      have hi := hd_ker i
      rw [Fin.sum_univ_succAbove _ j₀, hd_j₀, mul_zero, zero_add] at hi
      simpa [B, Matrix.mulVec, dotProduct] using hi
    have hd_succ : d ∘ j₀.succAbove = 0 := by
      have h1 := congrArg (B.adjugate *ᵥ ·) hB_mul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left hB_det
    intro j
    have hdj : d j = 0 := by
      by_cases hj : j = j₀
      · rw [hj]; exact hd_j₀
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
        rw [← hk]
        exact congrFun hd_succ k
    dsimp [d] at hdj
    linarith
  by_cases ht0 : t₀ = 0
  · intro j; rw [hy_eq j, ht0, zero_mul]
    have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  · -- Flip sign of v if t₀ < 0
    have hex_vt : ∃ (w : Fin (m + 1) → ℤ) (t : ℝ), w ≠ 0 ∧ 0 < t ∧
        (∀ i, ∑ j, A i j * w j = 0) ∧ (∀ j, |w j| ≤ Δ) ∧ (∀ j, y j = t * (w j : ℝ)) := by
      by_cases hpos : 0 < t₀
      · exact ⟨v, t₀, fun h => hvj₀_ne (congrFun h j₀), hpos, hv_ker, hv_bd, hy_eq⟩
      · refine ⟨fun j => -v j, -t₀, fun h => hvj₀_ne (by have := congrFun h j₀; dsimp at this; omega),
          by linarith [lt_of_le_of_ne (le_of_not_gt hpos) ht0], fun i => ?_, fun j => ?_, fun j => ?_⟩
        · simp_rw [mul_neg, Finset.sum_neg_distrib, hv_ker i, neg_zero]
        · rw [abs_neg]; exact hv_bd j
        · rw [hy_eq j]; push_cast; ring
    obtain ⟨w, t, hw_ne, ht_pos, hw_ker, hw_bd, hy_w⟩ := hex_vt
    have hw_nn : ∀ j, 0 ≤ w j := by
      intro j
      have : (0 : ℝ) ≤ t * (w j : ℝ) := by rw [← hy_w j]; exact hy_nn j
      have : (0 : ℝ) ≤ (w j : ℝ) := by nlinarith
      exact_mod_cast this
    have hnot : ¬ (∀ j, 0 ≤ w j ∧ (w j : ℝ) < y j + 1) := fun h => hw_ne (hiso w hw_ker h)
    push Not at hnot
    obtain ⟨j₁, hj₁⟩ := hnot
    have hj₁_le : y j₁ + 1 ≤ (w j₁ : ℝ) := hj₁ (hw_nn j₁)
    rw [hy_w j₁] at hj₁_le
    have hw1_hi : w j₁ ≤ Δ := (le_abs_self _).trans (hw_bd j₁)
    have hw1_lo : 1 ≤ w j₁ := by
      have : (0 : ℝ) ≤ t * (w j₁ : ℝ) := mul_nonneg ht_pos.le (by exact_mod_cast hw_nn j₁)
      have : (1 : ℝ) ≤ (w j₁ : ℝ) := by linarith
      exact_mod_cast this
    have ht_le : t ≤ ((Δ : ℝ) - 1) / (Δ : ℝ) := by
      have hΔ_pos : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
      have hw1_r : (w j₁ : ℝ) ≤ Δ := by exact_mod_cast hw1_hi
      have hw1_pos : (0 : ℝ) < (w j₁ : ℝ) := by exact_mod_cast (by omega : 0 < w j₁)
      rw [le_div_iff₀ hΔ_pos]
      nlinarith only [hj₁_le, hw1_r, hw1_pos, hΔ_pos]
    intro j
    rw [hy_w j]
    have hΔ_pos : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
    have hwj_nn : (0 : ℝ) ≤ (w j : ℝ) := by exact_mod_cast hw_nn j
    have hwj_le : (w j : ℝ) ≤ Δ := by exact_mod_cast (le_abs_self _).trans (hw_bd j)
    have h1 : t * (w j : ℝ) ≤ (((Δ : ℝ) - 1) / (Δ : ℝ)) * (Δ : ℝ) := by
      apply mul_le_mul ht_le hwj_le hwj_nn
      apply div_nonneg
      · have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
        linarith
      · exact hΔ_pos.le
    rwa [div_mul_cancel₀ _ hΔ_pos.ne'] at h1

/-! ### Part 6: Case `n = m + 2` (2D kernel lattice + minor duality + 2D proximity) -/

private lemma equiv_of_inj_miss_two {m : ℕ} {e : Fin m → Fin (m + 2)}
    (he : Function.Injective e) {j k : Fin (m + 2)} (hjk : j ≠ k)
    (hj : ∀ r, e r ≠ j) (hk : ∀ r, e r ≠ k) :
    ∃ ψ : Fin m ⊕ Fin 2 ≃ Fin (m + 2),
      (∀ r, ψ (Sum.inl r) = e r) ∧ ψ (Sum.inr 0) = j ∧ ψ (Sum.inr 1) = k := by
  let f : Fin m ⊕ Fin 2 → Fin (m + 2) := fun x =>
    match x with
    | Sum.inl r => e r
    | Sum.inr 0 => j
    | Sum.inr 1 => k
  have hf_inj : Function.Injective f := by
    rintro (r₁ | a₁) (r₂ | a₂) h
    · exact congrArg Sum.inl (he h)
    · fin_cases a₂
      · exact (hj r₁ h).elim
      · exact (hk r₁ h).elim
    · fin_cases a₁
      · exact (hj r₂ h.symm).elim
      · exact (hk r₂ h.symm).elim
    · fin_cases a₁ <;> fin_cases a₂
      · rfl
      · exact (hjk h).elim
      · exact (hjk h.symm).elim
      · rfl
  have hf_bij : Function.Bijective f := by
    have hcard : Fintype.card (Fin m ⊕ Fin 2) = Fintype.card (Fin (m + 2)) := by
      simp
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  exact ⟨Equiv.ofBijective f hf_bij, fun _ => rfl, rfl, rfl⟩

private lemma exists_miss_two_of_inj {m : ℕ} {e : Fin m → Fin (m + 2)}
    (he : Function.Injective e) :
    ∃ j k : Fin (m + 2), j ≠ k ∧ (∀ r, e r ≠ j) ∧ (∀ r, e r ≠ k) := by
  let S : Finset (Fin (m + 2)) := Finset.univ \ Finset.univ.image e
  have hcard : S.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, k, hjk, hS⟩ := Finset.card_eq_two.mp hcard
  refine ⟨j, k, hjk, fun r hr => ?_, fun r hr => ?_⟩
  · have hjS : j ∈ S := by rw [hS]; simp
    exact (Finset.mem_sdiff.mp hjS).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
  · have hkS : k ∈ S := by rw [hS]; simp
    exact (Finset.mem_sdiff.mp hkS).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)

private lemma exists_inj_miss_two {m : ℕ} {j k : Fin (m + 2)} (hjk : j ≠ k) :
    ∃ e : Fin m → Fin (m + 2), Function.Injective e ∧ (∀ r, e r ≠ j) ∧ (∀ r, e r ≠ k) := by
  let S : Finset (Fin (m + 2)) := (Finset.univ.erase j).erase k
  have hcard : S.card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  let eqv : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun r => (eqv r).1, fun r₁ r₂ h => eqv.injective (Subtype.ext h), fun r => ?_, fun r => ?_⟩
  · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (eqv r).2).2).1
  · exact (Finset.mem_erase.mp (eqv r).2).1

private lemma case_plus_two {m Δ : ℕ} (hΔ : 2 ≤ Δ)
    (A : Matrix (Fin m) (Fin (m + 2)) ℤ)
    (hg : Finset.univ.gcd (minor A) = 1)
    (hb : ∀ e, |minor A e| ≤ Δ)
    (y : Fin (m + 2) → ℝ)
    (hy_nn : ∀ j, 0 ≤ y j)
    (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0)
    (hiso : ∀ w : Fin (m + 2) → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
      (∀ j, 0 ≤ w j ∧ (w j : ℝ) < y j + 1) → w = 0) :
    ∀ j, y j ≤ (Δ : ℝ) - 1 := by
  obtain ⟨e₀, he₀⟩ := exists_nonzero_minor A hg
  have he₀_inj := minor_ne_zero_inj he₀
  obtain ⟨p, q, hpq, hp_not, hq_not⟩ := exists_miss_two_of_inj he₀_inj
  obtain ⟨ψ₀, hψ₀_l, hψ₀_0, hψ₀_1⟩ := equiv_of_inj_miss_two he₀_inj hpq hp_not hq_not
  let B₀ : Matrix (Fin m) (Fin m) ℤ := A.submatrix id e₀
  let d₀ : ℤ := B₀.det
  have hd₀_ne : d₀ ≠ 0 := he₀
  -- Helper: any kernel vector (over ℝ or ℤ) vanishing at p and q is 0
  have hker_zero_ℝ : ∀ z : Fin (m + 2) → ℝ,
      (∀ i, ∑ j, (A i j : ℝ) * z j = 0) → z p = 0 → z q = 0 → z = 0 := by
    intro z hz hzp hzq
    let B₀_ℝ : Matrix (Fin m) (Fin m) ℝ := B₀.map (Int.castRingHom ℝ)
    have hB₀_det : B₀_ℝ.det ≠ 0 := by
      have : B₀_ℝ.det = (d₀ : ℝ) := by
        simpa [B₀_ℝ, d₀] using ((Int.castRingHom ℝ).map_det B₀).symm
      rw [this]; exact_mod_cast hd₀_ne
    have hmul : B₀_ℝ *ᵥ (z ∘ e₀) = 0 := by
      ext i
      have hi := hz i
      rw [← Equiv.sum_comp ψ₀, Fintype.sum_sum_type, Fin.sum_univ_two] at hi
      simp only [hψ₀_l, hψ₀_0, hψ₀_1, hzp, hzq, mul_zero, add_zero] at hi
      simpa [B₀_ℝ, B₀, Matrix.mulVec, dotProduct] using hi
    have hze : z ∘ e₀ = 0 := by
      have h1 := congrArg (B₀_ℝ.adjugate *ᵥ ·) hmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left hB₀_det
    funext j
    rcases (ψ₀.surjective j) with ⟨r | a, rfl⟩
    · rw [hψ₀_l]; exact congrFun hze r
    · fin_cases a
      · change z (ψ₀ (Sum.inr 0)) = 0; rw [hψ₀_0]; exact hzp
      · change z (ψ₀ (Sum.inr 1)) = 0; rw [hψ₀_1]; exact hzq
  have hker_zero_ℤ : ∀ w : Fin (m + 2) → ℤ,
      (∀ i, ∑ j, A i j * w j = 0) → w p = 0 → w q = 0 → w = 0 := by
    intro w hw hwp hwq
    have hz := hker_zero_ℝ (fun j => (w j : ℝ)) (fun i => by exact_mod_cast hw i)
      (by exact_mod_cast hwp) (by exact_mod_cast hwq)
    funext j
    have hj : (w j : ℝ) = 0 := congrFun hz j
    exact_mod_cast hj
  -- Construct integer kernel vectors with (w₁ p, w₁ q) = (d₀, 0) and (w₂ p, w₂ q) = (0, d₀)
  have hex_w₁ : ∃ w : Fin (m + 2) → ℤ, (∀ i, ∑ j, A i j * w j = 0) ∧ w p = d₀ ∧ w q = 0 := by
    let col_p : Fin m → ℤ := fun i => A i p
    let x : Fin m → ℤ := -(B₀.adjugate *ᵥ col_p)
    let w : Fin (m + 2) → ℤ := fun j =>
      match ψ₀.symm j with
      | Sum.inl r => x r
      | Sum.inr 0 => d₀
      | Sum.inr 1 => 0
    have hwp : w p = d₀ := by
      dsimp [w]; rw [← hψ₀_0, Equiv.symm_apply_apply]
    have hwq : w q = 0 := by
      dsimp [w]; rw [← hψ₀_1, Equiv.symm_apply_apply]
    have hwe : ∀ r, w (e₀ r) = x r := by
      intro r; dsimp [w]; rw [← hψ₀_l, Equiv.symm_apply_apply]
    refine ⟨w, fun i => ?_, hwp, hwq⟩
    rw [← Equiv.sum_comp ψ₀, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [hψ₀_l, hψ₀_0, hψ₀_1, hwe, hwp, hwq, mul_zero, add_zero]
    have hBx : (B₀ *ᵥ x) i = -(d₀ * A i p) := by
      dsimp [x]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      simp [col_p, d₀]
    have hsum : ∑ r : Fin m, A i (e₀ r) * x r = (B₀ *ᵥ x) i := rfl
    rw [hsum, hBx]; ring
  have hex_w₂ : ∃ w : Fin (m + 2) → ℤ, (∀ i, ∑ j, A i j * w j = 0) ∧ w p = 0 ∧ w q = d₀ := by
    let col_q : Fin m → ℤ := fun i => A i q
    let x : Fin m → ℤ := -(B₀.adjugate *ᵥ col_q)
    let w : Fin (m + 2) → ℤ := fun j =>
      match ψ₀.symm j with
      | Sum.inl r => x r
      | Sum.inr 0 => 0
      | Sum.inr 1 => d₀
    have hwp : w p = 0 := by
      dsimp [w]; rw [← hψ₀_0, Equiv.symm_apply_apply]
    have hwq : w q = d₀ := by
      dsimp [w]; rw [← hψ₀_1, Equiv.symm_apply_apply]
    have hwe : ∀ r, w (e₀ r) = x r := by
      intro r; dsimp [w]; rw [← hψ₀_l, Equiv.symm_apply_apply]
    refine ⟨w, fun i => ?_, hwp, hwq⟩
    rw [← Equiv.sum_comp ψ₀, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [hψ₀_l, hψ₀_0, hψ₀_1, hwe, hwp, hwq, mul_zero, zero_add]
    have hBx : (B₀ *ᵥ x) i = -(d₀ * A i q) := by
      dsimp [x]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      simp [col_q, d₀]
    have hsum : ∑ r : Fin m, A i (e₀ r) * x r = (B₀ *ᵥ x) i := rfl
    rw [hsum, hBx]; ring
  -- Construct ℤ-basis (u, v) of ker_ℤ(A) via two Nat.find minimizations
  classical
  have hex_x₀ : ∃ k : ℕ, 0 < k ∧ ∃ w : Fin (m + 2) → ℤ,
      (∀ i, ∑ j, A i j * w j = 0) ∧ w p = (k : ℤ) ∧ w q = 0 := by
    obtain ⟨w, hw, hwp, hwq⟩ := hex_w₁
    by_cases hpos : 0 < d₀
    · exact ⟨d₀.natAbs, Int.natAbs_pos.mpr hd₀_ne, w, hw, by rw [hwp]; omega, hwq⟩
    · refine ⟨d₀.natAbs, Int.natAbs_pos.mpr hd₀_ne, fun j => -w j, fun i => ?_, ?_, ?_⟩
      · simp_rw [mul_neg, Finset.sum_neg_distrib, hw i, neg_zero]
      · dsimp; rw [hwp]; omega
      · dsimp; rw [hwq, neg_zero]
  let x₀ : ℕ := Nat.find hex_x₀
  have hx₀_spec := Nat.find_spec hex_x₀
  have hx₀_pos : 0 < x₀ := hx₀_spec.1
  obtain ⟨u, hu_ker, hup, huq⟩ := hx₀_spec.2
  have hex_y₀ : ∃ k : ℕ, 0 < k ∧ ∃ w : Fin (m + 2) → ℤ,
      (∀ i, ∑ j, A i j * w j = 0) ∧ w q = (k : ℤ) := by
    obtain ⟨w, hw, _, hwq⟩ := hex_w₂
    by_cases hpos : 0 < d₀
    · exact ⟨d₀.natAbs, Int.natAbs_pos.mpr hd₀_ne, w, hw, by rw [hwq]; omega⟩
    · refine ⟨d₀.natAbs, Int.natAbs_pos.mpr hd₀_ne, fun j => -w j, fun i => ?_, ?_⟩
      · simp_rw [mul_neg, Finset.sum_neg_distrib, hw i, neg_zero]
      · dsimp; rw [hwq]; omega
  let y₀ : ℕ := Nat.find hex_y₀
  have hy₀_spec := Nat.find_spec hex_y₀
  have hy₀_pos : 0 < y₀ := hy₀_spec.1
  obtain ⟨v, hv_ker, hvq⟩ := hy₀_spec.2
  have huv_span : ∀ w : Fin (m + 2) → ℤ, (∀ i, ∑ j, A i j * w j = 0) →
      ∃ a b : ℤ, ∀ j, w j = a * u j + b * v j := by
    intro w hw
    let b : ℤ := w q / (y₀ : ℤ)
    let w' : Fin (m + 2) → ℤ := fun j => w j - b * v j
    have hw'_ker : ∀ i, ∑ j, A i j * w' j = 0 := by
      intro i
      calc ∑ j, A i j * (w j - b * v j)
          = (∑ j, A i j * w j) - b * ∑ j, A i j * v j := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [hw i, hv_ker i, mul_zero, sub_zero]
    have hw'q : w' q = 0 := by
      have hmod : w' q = w q % (y₀ : ℤ) := by
        dsimp [w', b]; rw [hvq]
        have := Int.mul_ediv_add_emod (w q) (y₀ : ℤ)
        linarith
      have hnn : 0 ≤ w' q := by rw [hmod]; exact Int.emod_nonneg _ (by omega)
      have hlt : w' q < (y₀ : ℤ) := by rw [hmod]; exact Int.emod_lt_of_pos _ (by omega)
      by_contra hne
      have hmin := Nat.find_min hex_y₀ (show (w' q).toNat < y₀ by omega)
      exact hmin ⟨by omega, w', hw'_ker, by omega⟩
    let a : ℤ := w' p / (x₀ : ℤ)
    let w'' : Fin (m + 2) → ℤ := fun j => w' j - a * u j
    have hw''_ker : ∀ i, ∑ j, A i j * w'' j = 0 := by
      intro i
      calc ∑ j, A i j * (w' j - a * u j)
          = (∑ j, A i j * w' j) - a * ∑ j, A i j * u j := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [hw'_ker i, hu_ker i, mul_zero, sub_zero]
    have hw''q : w'' q = 0 := by dsimp [w'']; rw [hw'q, huq, mul_zero, sub_zero]
    have hw''p : w'' p = 0 := by
      have hmod : w'' p = w' p % (x₀ : ℤ) := by
        dsimp [w'', a]; rw [hup]
        have := Int.mul_ediv_add_emod (w' p) (x₀ : ℤ)
        linarith
      have hnn : 0 ≤ w'' p := by rw [hmod]; exact Int.emod_nonneg _ (by omega)
      have hlt : w'' p < (x₀ : ℤ) := by rw [hmod]; exact Int.emod_lt_of_pos _ (by omega)
      by_contra hne
      have hmin := Nat.find_min hex_x₀ (show (w'' p).toNat < x₀ by omega)
      exact hmin ⟨by omega, w'', hw''_ker, by omega, hw''q⟩
    have hw''0 : w'' = 0 := hker_zero_ℤ w'' hw''_ker hw''p hw''q
    refine ⟨a, b, fun j => ?_⟩
    have := congrFun hw''0 j
    dsimp [w'', w'] at this
    linarith
  have huv_unique : ∀ a b : ℤ, (∀ j, a * u j + b * v j = 0) → a = 0 ∧ b = 0 := by
    intro a b h
    have hq := h q
    rw [huq, mul_zero, zero_add, hvq] at hq
    have hb0 : b = 0 := (mul_eq_zero.mp hq).resolve_right (by omega)
    have hp := h p
    rw [hb0, zero_mul, add_zero, hup] at hp
    have ha0 : a = 0 := (mul_eq_zero.mp hp).resolve_right (by omega)
    exact ⟨ha0, hb0⟩
  -- Minor proportionality via block matrix determinant M(j, k) * N
  let δ : Fin (m + 2) → Fin (m + 2) → ℤ := fun j k => u j * v k - u k * v j
  have hδ_pq : δ p q = (x₀ : ℤ) * (y₀ : ℤ) := by dsimp [δ]; rw [hup, huq, hvq]; ring
  let N : Matrix (Fin (m + 2)) (Fin m ⊕ Fin 2) ℤ := fun r c =>
    match c with
    | Sum.inl i => if r = e₀ i then 1 else 0
    | Sum.inr 0 => u r
    | Sum.inr 1 => v r
  let detN : ℤ := (N.submatrix ψ₀ id).det
  have hprop : ∀ (e : Fin m → Fin (m + 2)) (he : Function.Injective e)
      (j k : Fin (m + 2)) (hjk : j ≠ k) (hj : ∀ r, e r ≠ j) (hk : ∀ r, e r ≠ k),
      |minor A e| * |detN| = |d₀| * |δ j k| := by
    intro e he j k hjk hj hk
    obtain ⟨ψ, hψ_l, hψ_0, hψ_1⟩ := equiv_of_inj_miss_two he hjk hj hk
    let M : Matrix (Fin m ⊕ Fin 2) (Fin (m + 2)) ℤ := fun r c =>
      match r with
      | Sum.inl i => A i c
      | Sum.inr 0 => if c = j then 1 else 0
      | Sum.inr 1 => if c = k then 1 else 0
    have hMN_eq : M * N = (M.submatrix id ψ) * (N.submatrix ψ id) := by
      ext r c
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      exact (Equiv.sum_comp ψ (fun t => M r t * N t c)).symm
    have hMN_det : (M * N).det = d₀ * δ j k := by
      let C : Matrix (Fin 2) (Fin m) ℤ := fun a i => (M * N) (Sum.inr a) (Sum.inl i)
      let D2 : Matrix (Fin 2) (Fin 2) ℤ := !![u j, v j; u k, v k]
      have hblocks : M * N = Matrix.fromBlocks B₀ 0 C D2 := by
        ext (i | a) (i' | b)
        · change ∑ c, A i c * (if c = e₀ i' then 1 else 0) = A i (e₀ i')
          simp
        · fin_cases b
          · change ∑ c, A i c * u c = 0
            exact hu_ker i
          · change ∑ c, A i c * v c = 0
            exact hv_ker i
        · rfl
        · fin_cases a <;> fin_cases b
          · change ∑ c, (if c = j then 1 else 0) * u c = u j; simp
          · change ∑ c, (if c = j then 1 else 0) * v c = v j; simp
          · change ∑ c, (if c = k then 1 else 0) * u c = u k; simp
          · change ∑ c, (if c = k then 1 else 0) * v c = v k; simp
      rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two]
      simp only [D2, d₀, δ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hMψ_det : (M.submatrix id ψ).det = minor A e := by
      let U : Matrix (Fin m) (Fin 2) ℤ := fun i b => (M.submatrix id ψ) (Sum.inl i) (Sum.inr b)
      have hblocks : M.submatrix id ψ = Matrix.fromBlocks (A.submatrix id e) U 0 (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        ext (i | a) (i' | b)
        · change A i (ψ (Sum.inl i')) = A i (e i')
          rw [hψ_l]
        · rfl
        · fin_cases a
          · change (if ψ (Sum.inl i') = j then 1 else 0) = 0
            simp [hψ_l, hj i']
          · change (if ψ (Sum.inl i') = k then 1 else 0) = 0
            simp [hψ_l, hk i']
        · fin_cases a <;> fin_cases b
          · change (if ψ (Sum.inr 0) = j then 1 else 0) = 1; simp [hψ_0]
          · change (if ψ (Sum.inr 1) = j then 1 else 0) = 0; simp [hψ_1, hjk.symm]
          · change (if ψ (Sum.inr 0) = k then 1 else 0) = 0; simp [hψ_0, hjk]
          · change (if ψ (Sum.inr 1) = k then 1 else 0) = 1; simp [hψ_1]
      rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      rfl
    have hNψ_abs : |(N.submatrix ψ id).det| = |detN| := by
      let σ : Equiv.Perm (Fin m ⊕ Fin 2) := ψ.trans ψ₀.symm
      have hsub : N.submatrix ψ id = (N.submatrix ψ₀ id).submatrix σ id := by
        ext r c; simp [σ, Matrix.submatrix_apply]
      rw [hsub, Matrix.det_permute, abs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp [detN]
    have hdet_eq : (M.submatrix id ψ).det * (N.submatrix ψ id).det = d₀ * δ j k := by
      rw [← Matrix.det_mul, ← hMN_eq, hMN_det]
    have habs := congrArg abs hdet_eq
    rw [abs_mul, abs_mul, hMψ_det, hNψ_abs] at habs
    exact habs
  have hdetN_eq : |detN| = (x₀ : ℤ) * (y₀ : ℤ) := by
    have h0 := hprop e₀ he₀_inj p q hpq hp_not hq_not
    have hminor0 : minor A e₀ = d₀ := rfl
    rw [hminor0, hδ_pq] at h0
    have hxy_pos : (0 : ℤ) ≤ (x₀ : ℤ) * (y₀ : ℤ) := by positivity
    rw [abs_of_nonneg hxy_pos] at h0
    exact mul_left_cancel₀ (abs_ne_zero.mpr hd₀_ne) h0
  -- Prove |d₀| = x₀ * y₀ using saturation of ker_ℤ(A) = ℤ u + ℤ v and gcd(minor A) = 1
  have hd₀_eq_xy : |d₀| = (x₀ : ℤ) * (y₀ : ℤ) := by
    let X : ℕ := x₀ * y₀
    let Y : ℕ := d₀.natAbs
    have hX_pos : 0 < X := Nat.mul_pos hx₀_pos hy₀_pos
    have hY_pos : 0 < Y := Int.natAbs_pos.mpr hd₀_ne
    let g : ℕ := Nat.gcd X Y
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left Y hX_pos
    let s : ℕ := X / g
    let t : ℕ := Y / g
    have hs_eq : g * s = X := Nat.mul_div_cancel' (Nat.gcd_dvd_left X Y)
    have ht_eq : g * t = Y := Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y)
    have hcop : Nat.Coprime s t := Nat.coprime_div_gcd_div_gcd hg_pos
    have hrel_nat : ∀ (e : Fin m → Fin (m + 2)) (he : Function.Injective e)
        (j k : Fin (m + 2)) (hjk : j ≠ k) (hj : ∀ r, e r ≠ j) (hk : ∀ r, e r ≠ k),
        (minor A e).natAbs * s = t * (δ j k).natAbs := by
      intro e he j k hjk hj hk
      have h := hprop e he j k hjk hj hk
      rw [hdetN_eq] at h
      have hnat : (minor A e).natAbs * X = Y * (δ j k).natAbs := by
        zify
        simpa [X, Y, Int.natCast_natAbs] using h
      rw [← hs_eq, ← ht_eq] at hnat
      have : g * ((minor A e).natAbs * s) = g * (t * (δ j k).natAbs) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
    -- Step A: s = 1 (saturation of ℤ-basis (u, v))
    have hs1 : s = 1 := by
      by_contra hs_ne
      obtain ⟨pr, hpr_prime, hpr_dvd⟩ := Nat.exists_prime_and_dvd hs_ne
      have hpr_dvd_δ : ∀ j k, (pr : ℤ) ∣ δ j k := by
        intro j k
        by_cases hjk : j = k
        · rw [hjk]; simp [δ]
        · obtain ⟨e, he, hj, hk⟩ := exists_inj_miss_two hjk
          have hrel := hrel_nat e he j k hjk hj hk
          have hsdvd : s ∣ (δ j k).natAbs :=
            hcop.dvd_of_dvd_mul_left ⟨(minor A e).natAbs, by linarith⟩
          have hpdvd : pr ∣ (δ j k).natAbs := dvd_trans hpr_dvd hsdvd
          exact Int.natCast_dvd.mpr hpdvd
      have hex_j₀ : ∃ j₀, ¬ ((pr : ℤ) ∣ u j₀) := by
        by_contra hall
        push Not at hall
        let u' : Fin (m + 2) → ℤ := fun j => u j / (pr : ℤ)
        have hu'_mul : ∀ j, (pr : ℤ) * u' j = u j := fun j =>
          Int.mul_ediv_cancel' (hall j)
        have hu'_ker : ∀ i, ∑ j, A i j * u' j = 0 := by
          intro i
          have hpr_ne : (pr : ℤ) ≠ 0 := by exact_mod_cast hpr_prime.ne_zero
          apply mul_left_cancel₀ hpr_ne
          rw [mul_zero, Finset.mul_sum]
          have : ∑ j, (pr : ℤ) * (A i j * u' j) = ∑ j, A i j * u j := by
            apply Finset.sum_congr rfl; intro j _
            calc (pr : ℤ) * (A i j * u' j) = A i j * ((pr : ℤ) * u' j) := by ring
              _ = A i j * u j := by rw [hu'_mul j]
          rw [this, hu_ker i]
        obtain ⟨a, b, hab⟩ := huv_span u' hu'_ker
        have hzero : ∀ j, ((pr : ℤ) * a - 1) * u j + ((pr : ℤ) * b) * v j = 0 := by
          intro j
          have h1 := hu'_mul j
          rw [hab j] at h1
          linarith
        have ha := (huv_unique ((pr : ℤ) * a - 1) ((pr : ℤ) * b) hzero).1
        have hpr_dvd_1 : (pr : ℤ) ∣ 1 := ⟨a, by linarith⟩
        have hpr1 : pr ∣ 1 := Int.natCast_dvd_natCast.mp hpr_dvd_1
        exact hpr_prime.not_dvd_one hpr1
      obtain ⟨j₀, hj₀_ndvd⟩ := hex_j₀
      let w : Fin (m + 2) → ℤ := fun k => (v j₀ * u k - u j₀ * v k) / (pr : ℤ)
      have hw_mul : ∀ k, (pr : ℤ) * w k = v j₀ * u k - u j₀ * v k := by
        intro k
        have hdvd : (pr : ℤ) ∣ v j₀ * u k - u j₀ * v k := by
          have : v j₀ * u k - u j₀ * v k = -δ j₀ k := by dsimp [δ]; ring
          rw [this]; exact dvd_neg.mpr (hpr_dvd_δ j₀ k)
        exact Int.mul_ediv_cancel' hdvd
      have hw_ker : ∀ i, ∑ k, A i k * w k = 0 := by
        intro i
        have hpr_ne : (pr : ℤ) ≠ 0 := by exact_mod_cast hpr_prime.ne_zero
        apply mul_left_cancel₀ hpr_ne
        rw [mul_zero, Finset.mul_sum]
        have : ∑ k, (pr : ℤ) * (A i k * w k) =
            v j₀ * (∑ k, A i k * u k) - u j₀ * (∑ k, A i k * v k) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro k _
          calc (pr : ℤ) * (A i k * w k) = A i k * ((pr : ℤ) * w k) := by ring
            _ = A i k * (v j₀ * u k - u j₀ * v k) := by rw [hw_mul k]
            _ = v j₀ * (A i k * u k) - u j₀ * (A i k * v k) := by ring
        rw [this, hu_ker i, hv_ker i, mul_zero, mul_zero, sub_zero]
      obtain ⟨a, b, hab⟩ := huv_span w hw_ker
      have hzero : ∀ k, ((pr : ℤ) * a - v j₀) * u k + ((pr : ℤ) * b + u j₀) * v k = 0 := by
        intro k
        have h1 := hw_mul k
        rw [hab k] at h1
        linarith
      have hb0 := (huv_unique ((pr : ℤ) * a - v j₀) ((pr : ℤ) * b + u j₀) hzero).2
      exact hj₀_ndvd ⟨-b, by linarith⟩
    -- Step B: t = 1 (from gcd(minor A) = 1)
    have ht1 : t = 1 := by
      have ht_dvd_all : ∀ e : Fin m → Fin (m + 2), (t : ℤ) ∣ minor A e := by
        intro e
        by_cases he : Function.Injective e
        · obtain ⟨j, k, hjk, hj, hk⟩ := exists_miss_two_of_inj he
          have hrel := hrel_nat e he j k hjk hj hk
          rw [hs1, mul_one] at hrel
          exact Int.natCast_dvd.mpr ⟨(δ j k).natAbs, hrel⟩
        · have h0 : minor A e = 0 := by
            by_contra hne; exact he (minor_ne_zero_inj hne)
          rw [h0]; exact dvd_zero _
      have ht_dvd_1 : (t : ℤ) ∣ 1 := by
        rw [← hg]
        exact Finset.dvd_gcd (fun e _ => ht_dvd_all e)
      exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp ht_dvd_1)
    have hXY : Y = X := by rw [← ht_eq, ← hs_eq, hs1, ht1]
    have h1 : (Y : ℤ) = (X : ℤ) := by exact_mod_cast hXY
    simpa [X, Y, Int.natCast_natAbs] using h1
  -- Therefore |δ j k| ≤ Δ for ALL j, k!
  have hδ_bd : ∀ j k, |δ j k| ≤ Δ := by
    intro j k
    by_cases hjk : j = k
    · rw [hjk]; simp [δ]
    · obtain ⟨e, he, hj, hk⟩ := exists_inj_miss_two hjk
      have h := hprop e he j k hjk hj hk
      rw [hdetN_eq, ← hd₀_eq_xy] at h
      have heq : |δ j k| = |minor A e| := by
        have h1 : |d₀| * |δ j k| = |d₀| * |minor A e| := by linarith
        exact mul_left_cancel₀ (abs_ne_zero.mpr hd₀_ne) h1
      rw [heq]; exact hb e
  -- Express y = p₁ • u + p₂ • v in ℝ² and apply proximity_2d!
  let p₂ : ℝ := y q / (y₀ : ℝ)
  let p₁ : ℝ := (y p - p₂ * (v p : ℝ)) / (x₀ : ℝ)
  have hy_eq : ∀ j, y j = (u j : ℝ) * p₁ + (v j : ℝ) * p₂ := by
    let d : Fin (m + 2) → ℝ := fun j => y j - ((u j : ℝ) * p₁ + (v j : ℝ) * p₂)
    have hx₀_r : (x₀ : ℝ) ≠ 0 := by exact_mod_cast hx₀_pos.ne'
    have hy₀_r : (y₀ : ℝ) ≠ 0 := by exact_mod_cast hy₀_pos.ne'
    have hdp : d p = 0 := by
      dsimp [d, p₁]; rw [hup, show (Nat.find hex_x₀ : ℤ) = (x₀ : ℤ) from rfl]
      push_cast; field_simp [hx₀_r]; ring
    have hdq : d q = 0 := by
      dsimp [d, p₂]; rw [huq, hvq, show (Nat.find hex_y₀ : ℤ) = (y₀ : ℤ) from rfl]
      push_cast; field_simp [hy₀_r]; ring
    have hd_ker : ∀ i, ∑ j, (A i j : ℝ) * d j = 0 := by
      intro i
      have hu_r : ∑ j, (A i j : ℝ) * (u j : ℝ) = 0 := by exact_mod_cast hu_ker i
      have hv_r : ∑ j, (A i j : ℝ) * (v j : ℝ) = 0 := by exact_mod_cast hv_ker i
      calc ∑ j, (A i j : ℝ) * (y j - ((u j : ℝ) * p₁ + (v j : ℝ) * p₂))
          = (∑ j, (A i j : ℝ) * y j) - p₁ * (∑ j, (A i j : ℝ) * (u j : ℝ)) -
              p₂ * (∑ j, (A i j : ℝ) * (v j : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [hy i, hu_r, hv_r, mul_zero, mul_zero, sub_zero, sub_zero]
    have hd0 := hker_zero_ℝ d hd_ker hdp hdq
    intro j
    have := congrFun hd0 j
    dsimp [d] at this
    linarith
  let b : Fin (m + 2) → ℤ × ℤ := fun j => (u j, v j)
  have h2d := proximity_2d hΔ b
    (fun j k => by dsimp [b, det2]; rw [show u j * v k - v j * u k = δ j k by dsimp [δ]; ring]; exact hδ_bd j k)
    ⟨p, q, by dsimp [b, det2]; rw [show u p * v q - v p * u q = δ p q by dsimp [δ]; ring, hδ_pq]; positivity⟩
    (p₁, p₂)
    (fun j => by dsimp [rdot, b]; rw [← hy_eq j]; exact hy_nn j)
    (fun w hw => by
      let z : Fin (m + 2) → ℤ := fun j => w.1 * u j + w.2 * v j
      have hz_ker : ∀ i, ∑ j, A i j * z j = 0 := by
        intro i
        calc ∑ j, A i j * (w.1 * u j + w.2 * v j)
            = w.1 * (∑ j, A i j * u j) + w.2 * (∑ j, A i j * v j) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
          _ = 0 := by rw [hu_ker i, hv_ker i, mul_zero, mul_zero, add_zero]
      have hz_box : ∀ j, 0 ≤ z j ∧ (z j : ℝ) < y j + 1 := by
        intro j
        have hwj := hw j
        have hz_eq : z j = idot (b j) w := by dsimp [z, idot, b]; ring
        have hy_j : y j = rdot (b j) (p₁, p₂) := by dsimp [rdot, b]; exact hy_eq j
        rw [hz_eq, hy_j]; exact hwj
      have hz0 := hiso z hz_ker hz_box
      have huniq := huv_unique w.1 w.2 (fun j => congrFun hz0 j)
      exact Prod.ext huniq.1 huniq.2)
  intro j
  rw [hy_eq j]
  exact h2d j

/-! ### Part 7: Assembly of `OMA.R_g_ip_proximity_delta_minus_1_R1.H1` -/

theorem main : OMA.R_g_ip_proximity_delta_minus_1_R1.H1 := by
  intro m n A Δ hnm hΔ _hr hg hb y hy hiso
  obtain ⟨A', y', hg', hb', hy'_nn, hy'_abs, hy', hiso'⟩ := reduce_nonneg A hg hb y hy hiso
  obtain ⟨e, he⟩ := exists_nonzero_minor A' hg'
  have hm_le_n : m ≤ n := by
    have hcard := Fintype.card_le_of_injective e (minor_ne_zero_inj he)
    simpa using hcard
  have hbound : ∀ j, y' j ≤ (Δ : ℝ) - 1 := by
    have hcases : n = m ∨ n = m + 1 ∨ n = m + 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact case_eq hΔ A' hg' y' hy'
    · exact case_plus_one hΔ A' hg' hb' y' hy'_nn hy' hiso'
    · exact case_plus_two hΔ A' hg' hb' y' hy'_nn hy' hiso'
  intro j
  rw [hy'_abs j]
  exact hbound j

end OMA.IPProximityH1

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R1.H1 := OMA.IPProximityH1.main
