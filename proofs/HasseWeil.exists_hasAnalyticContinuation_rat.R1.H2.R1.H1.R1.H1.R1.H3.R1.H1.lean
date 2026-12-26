import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Minimal-model invariance lemmas (Silverman Prop. VII.1.3(b)) adapted from
-- HasseWeil.exists_hasAnalyticContinuation.R3 (@tanaeem-moosa, @strickvl, @samuelkahessay).

/-!
Proves `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1`:
for any globally minimal semistable integral Weierstrass curve `W : WeierstrassCurve ℤ`
with `W.Δ ≠ 0` and `IsCoprime W.c₄ W.Δ`, evaluates `(W.baseChange ℚ).LFunction p` at every
prime `p` in terms of `p + 1 - Nat.card W(ZMod p)` at good primes and the split/non-split
multiplicative sign `±1` at bad primes.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1

open IsDedekindDomain NumberField WeierstrassCurve IsDiscreteValuationRing IsLocalRing
open IsDedekindDomain.HeightOneSpectrum
open scoped Classical

section MinimalInvariance

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_le_one_iff_mem_range (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 ↔ ∃ r : R, algebraMap R K r = x := by
  constructor
  · intro hx
    have hmem : ∀ v : IsDedekindDomain.HeightOneSpectrum R, v.valuation K x ≤ 1 := by
      intro v
      have hv : v = IsDiscreteValuationRing.maximalIdeal R := by
        ext1
        exact IsLocalRing.eq_maximalIdeal v.isMaximal
      rw [hv]
      exact hx
    exact IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x hmem
  · rintro ⟨r, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) r

private lemma val_eq_one_iff_exists_unit (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x = 1 ↔
      ∃ u : Rˣ, algebraMap R K (u : R) = x := by
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact zero_ne_one hx
    obtain ⟨a, ha⟩ := (val_le_one_iff_mem_range (R := R) x).mp hx.le
    obtain ⟨b, hb⟩ := (val_le_one_iff_mem_range (R := R) x⁻¹).mp (by rw [map_inv₀, hx, inv_one])
    have hab : a * b = 1 :=
      IsFractionRing.injective R K (by rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hx0])
    exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩
  · rintro ⟨u, rfl⟩
    set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
    have h1 : v (algebraMap R K (u : R)) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u : R)
    have h2 : v (algebraMap R K (u⁻¹ : Rˣ).1) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u⁻¹ : Rˣ).1
    have hmul : v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    exact le_antisymm h1 (by
      by_contra hlt
      push Not at hlt
      have : v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) < 1 :=
        calc v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1)
            ≤ v (algebraMap R K (u : R)) * 1 := mul_le_mul_of_nonneg_left h2 zero_le
          _ = v (algebraMap R K (u : R)) := mul_one _
          _ < 1 := hlt
      exact this.ne hmul)

private lemma val_add_eq_left {v : Valuation K (WithZero (Multiplicative ℤ))} {a b : K}
    (h : v b < v a) : v (a + b) = v a :=
  v.map_add_eq_of_lt_left h

private lemma val_rst_le_one_of_isIntegral {W : WeierstrassCurve K} {C : VariableChange K}
    [hW : IsIntegral R W] [hCW : IsIntegral R (C • W)]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) C.r ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.s ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.t ≤ 1 := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have ha₁ : v W.a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R W⟩
  have ha₂ : v W.a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R W⟩
  have ha₃ : v W.a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R W⟩
  have ha₄ : v W.a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R W⟩
  have ha₆ : v W.a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R W⟩
  have h1 : v (W.a₁ + 2 * C.s) ≤ 1 := by
    have h : v (C • W).a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R (C • W)⟩
    simp only [variableChange_a₁, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hu, inv_one,
      one_mul] at h
    exact h
  have h2 : v (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ≤ 1 := by
    have h : v (C • W).a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R (C • W)⟩
    simp only [variableChange_a₂, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h3 : v (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h : v (C • W).a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R (C • W)⟩
    simp only [variableChange_a₃, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h4 : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
      2 * C.s * C.t) ≤ 1 := by
    have h : v (C • W).a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R (C • W)⟩
    simp only [variableChange_a₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h6 : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
      C.r * C.t * W.a₁) ≤ 1 := by
    have h : v (C • W).a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R (C • W)⟩
    simp only [variableChange_a₆, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have hv2_le : v 2 ≤ 1 := by
    simpa only [map_ofNat] using valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 2
  have hv3_le : v 3 ≤ 1 := by
    simpa only [map_ofNat] using valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 3
  have ht_of_hr : v C.r ≤ 1 → v C.t ≤ 1 := by
    intro hr
    by_contra ht
    push Not at ht
    have ht1 : (1 : WithZero (Multiplicative ℤ)) < v C.t := ht
    have ht2 : v C.t < v C.t ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans ht1) ht1
    have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) < v (C.t ^ 2) := by
      rw [map_pow]
      have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
          C.r * C.t * W.a₁) ≤ v C.t := by
        refine (v.map_sub _ _).trans (max_le ?_ ?_)
        · refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_add _ _).trans (max_le ?_ ?_)
            · refine (v.map_add _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le (ha₆.trans ht1.le) ?_)
                rw [map_mul]
                exact (mul_le_one₀ hr zero_le ha₄).trans ht1.le
              · rw [map_mul, map_pow]
                exact (mul_le_one₀ (pow_le_one₀ zero_le hr) zero_le ha₂).trans ht1.le
            · rw [map_pow]
              exact (pow_le_one₀ zero_le hr).trans ht1.le
          · rw [map_mul]
            exact mul_le_of_le_one_right zero_le ha₃
        · rw [map_mul, map_mul]
          calc v C.r * v C.t * v W.a₁ ≤ 1 * v C.t * 1 := by gcongr
            _ = v C.t := by simp
      exact hle.trans_lt ht2
    have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2 := by ring
    rw [h6'] at h6
    have heq : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
      rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
    rw [heq, map_pow] at h6
    exact not_lt_of_ge h6 (ht1.trans ht2)
  by_cases hv2 : v 2 = 1
  · have hs : v C.s ≤ 1 := by
      have h2s : v (2 * C.s) ≤ 1 := by
        have : 2 * C.s = (W.a₁ + 2 * C.s) - W.a₁ := by ring
        rw [this]
        exact (v.map_sub _ _).trans (max_le h1 ha₁)
      rwa [map_mul, hv2, one_mul] at h2s
    have hr : v C.r ≤ 1 := by
      by_contra hr
      push Not at hr
      have ht_le_r : v C.t ≤ v C.r := by
        have h2t : v (2 * C.t) ≤ v C.r := by
          have : 2 * C.t = (W.a₃ + C.r * W.a₁ + 2 * C.t) - W.a₃ - C.r * W.a₁ := by ring
          rw [this]
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le (h3.trans hr.le) (ha₃.trans hr.le))
          · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
        rwa [map_mul, hv2, one_mul] at h2t
      have hr0 : (0 : WithZero (Multiplicative ℤ)) < v C.r := zero_lt_one.trans hr
      have hr2 : v C.r < v C.r ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hr0 hr
      have hr3 : v C.r ^ 2 < v C.r ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hr0 2) hr
      have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁) < v (C.r ^ 3) := by
        rw [map_pow]
        have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
            C.r * C.t * W.a₁) ≤ v C.r ^ 2 := by
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_sub _ _).trans (max_le ?_ ?_)
            · refine (v.map_sub _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le ?_ ?_)
                · refine (v.map_add _ _).trans (max_le (ha₆.trans (hr.trans hr2).le) ?_)
                  rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₄).trans hr2.le
                · rw [map_mul, map_pow]
                  exact mul_le_of_le_one_right zero_le ha₂
              · rw [map_mul]
                exact ((mul_le_of_le_one_right zero_le ha₃).trans ht_le_r).trans hr2.le
            · rw [map_pow]; gcongr
          · rw [map_mul, map_mul]
            calc v C.r * v C.t * v W.a₁ ≤ v C.r * v C.r * 1 := by gcongr
              _ = v C.r ^ 2 := by rw [mul_one, sq]
        exact hle.trans_lt hr3
      have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
          C.t ^ 2 - C.r * C.t * W.a₁) := by ring
      rw [h6', val_add_eq_left hrest, map_pow] at h6
      exact not_lt_of_ge h6 ((hr.trans hr2).trans hr3)
    exact ⟨hr, hs, ht_of_hr hr⟩
  · have hv2_lt : v 2 < 1 := lt_of_le_of_ne hv2_le hv2
    have hv3 : v 3 = 1 := by
      have h32 : (3 : K) = 1 + 2 := by norm_num
      rw [h32, v.map_add_eq_of_lt_left (by simpa using hv2_lt), map_one]
    have hs : v C.s ≤ 1 := by
      by_contra hs
      push Not at hs
      have hs0 : (0 : WithZero (Multiplicative ℤ)) < v C.s := zero_lt_one.trans hs
      have hs2 : v C.s < v C.s ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hs0 hs
      have hr : v C.r = v C.s ^ 2 := by
        have h3r : (3 : K) * C.r = C.s ^ 2 + ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) -
            W.a₂ + C.s * W.a₁) := by ring
        have hrest : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) <
            v (C.s ^ 2) := by
          rw [map_pow]
          have hle : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) ≤ v C.s := by
            refine (v.map_add _ _).trans (max_le ?_ ?_)
            · exact (v.map_sub _ _).trans (max_le (h2.trans hs.le) (ha₂.trans hs.le))
            · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
          exact hle.trans_lt hs2
        have := congrArg v h3r
        rw [map_mul, hv3, one_mul, val_add_eq_left hrest, map_pow] at this
        exact this
      have hs3 : v C.s ^ 2 < v C.s ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 2) hs
      have hs4 : v C.s ^ 3 < v C.s ^ 4 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 3) hs
      have hs5 : v C.s ^ 4 < v C.s ^ 5 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 4) hs
      have hs6 : v C.s ^ 5 < v C.s ^ 6 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 5) hs
      have ht : v C.t = v C.s ^ 3 := by
        rcases lt_trichotomy (v C.t) (v C.s ^ 3) with hlt | heq | hgt
        · exfalso
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁) < v (C.r ^ 3) := by
            rw [map_pow, hr, ← pow_mul]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt
                        (hs3.trans (hs4.trans (hs5.trans hs6)))
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt (hs5.trans hs6)
                · rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₃).trans_lt
                    (hlt.trans (hs4.trans (hs5.trans hs6)))
              · rw [map_pow]
                have : v C.t ^ 2 < (v C.s ^ 3) ^ 2 := by
                  rw [sq, sq]; exact mul_lt_mul'' hlt hlt zero_le zero_le
                rwa [← pow_mul] at this
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.s ^ 2 * v C.s ^ 3 := mul_lt_mul_of_pos_left hlt (pow_pos hs0 2)
                _ = v C.s ^ 5 := by rw [← pow_add]
                _ < v C.s ^ 6 := hs6
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
              C.t ^ 2 - C.r * C.t * W.a₁) := by ring
          rw [h6', val_add_eq_left hrest, map_pow, hr, ← pow_mul] at h6
          exact not_lt_of_ge h6 (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
        · exact heq
        · exfalso
          have ht0 : (0 : WithZero (Multiplicative ℤ)) < v C.t := (pow_pos hs0 3).trans hgt
          have hs2_lt_t : v C.s ^ 2 < v C.t := hs3.trans hgt
          have h1_lt_t : (1 : WithZero (Multiplicative ℤ)) < v C.t := (hs.trans hs2).trans hs2_lt_t
          have ht2 : v C.t < v C.t ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right ht0 h1_lt_t
          have h6_lt_t2 : v C.s ^ 6 < v C.t ^ 2 := by
            have : (v C.s ^ 3) ^ 2 < v C.t ^ 2 := by
              rw [sq, sq]; exact mul_lt_mul'' hgt hgt zero_le zero_le
            rwa [← pow_mul] at this
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) < v (C.t ^ 2) := by
            rw [map_pow]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt (h1_lt_t.trans ht2)
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt (hs2_lt_t.trans ht2)
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt
                      ((hs5.trans hs6).trans h6_lt_t2)
                · rw [map_pow, hr, ← pow_mul]; exact h6_lt_t2
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt ht2
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.t * v C.t := mul_lt_mul_of_pos_right hs2_lt_t ht0
                _ = v C.t ^ 2 := (sq _).symm
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2 := by ring
          rw [h6'] at h6
          have heq' : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
            rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
          rw [heq', map_pow] at h6
          exact not_lt_of_ge h6 (h1_lt_t.trans ht2)
      have hrest : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ -
          2 * C.s * C.t) < v (3 * C.r ^ 2) := by
        rw [map_mul, hv3, one_mul, map_pow, hr, ← pow_mul]
        refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
          · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · exact ha₄.trans_lt (hs.trans (hs2.trans (hs3.trans hs4)))
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt (hs2.trans (hs3.trans hs4))
            · rw [map_mul, map_mul, hr]
              calc v 2 * v C.s ^ 2 * v W.a₂ ≤ 1 * v C.s ^ 2 * 1 := by gcongr
                _ = v C.s ^ 2 := by simp
                _ < v C.s ^ 4 := hs3.trans hs4
          · rw [map_mul]
            refine (mul_le_of_le_one_right zero_le ha₁).trans_lt ?_
            refine (v.map_add _ _).trans_lt (max_lt (ht.symm ▸ hs4) ?_)
            rw [map_mul, hr, ← pow_succ]
            exact hs4
        · rw [map_mul, map_mul, ht]
          calc v 2 * v C.s * v C.s ^ 3 = v 2 * v C.s ^ 4 := by rw [mul_assoc, ← pow_succ']
            _ < 1 * v C.s ^ 4 := mul_lt_mul_of_pos_right hv2_lt (pow_pos hs0 4)
            _ = v C.s ^ 4 := one_mul _
      have h4' : W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
          2 * C.s * C.t = 3 * C.r ^ 2 + (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
          (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t) := by ring
      rw [h4', val_add_eq_left hrest, map_mul, hv3, one_mul, map_pow, hr, ← pow_mul] at h4
      exact not_lt_of_ge h4 (hs.trans (hs2.trans (hs3.trans hs4)))
    have hr : v C.r ≤ 1 := by
      have h3r : v (3 * C.r) ≤ 1 := by
        have : 3 * C.r = (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁ + C.s ^ 2 := by
          ring
        rw [this]
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · refine (v.map_add _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le h2 ha₂)
          · rw [map_mul]; exact mul_le_one₀ hs zero_le ha₁
        · rw [map_pow]; exact pow_le_one₀ zero_le hs
      rwa [map_mul, hv3, one_mul] at h3r
    exact ⟨hr, hs, ht_of_hr hr⟩

private lemma exists_integral_variableChange_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    ∃ CR : VariableChange R, CR.map (algebraMap R K) = C := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have h1 : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    by_contra hlt
    push Not at hlt
    have hle := hW.val_Δ_maximal.2 (inferInstance : IsIntegral R (C • W))
      (by simpa [one_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul] using hle) hlt
  have h2 : valuation_Δ_aux R W ≤ valuation_Δ_aux R (C • W) := by
    by_contra hlt
    push Not at hlt
    have hinv : IsIntegral R (C⁻¹ • (C • W)) := by
      simpa [inv_smul_smul] using (inferInstance : IsIntegral R W)
    have hle := hCW.val_Δ_maximal.2 hinv (by simpa [one_smul, inv_smul_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul, inv_smul_smul] using hle) hlt
  have hΔ : v (C • W).Δ = v W.Δ := by
    have heq : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm h1 h2)
    simpa [valuation_Δ_aux_eq_of_isIntegral] using heq
  have hu : v (C.u : K) = 1 := by
    have hΔ0 : v W.Δ ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (W.isElliptic_iff.mp hE).ne_zero
    have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
      rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at hΔ
      exact mul_right_cancel₀ hΔ0 (by rw [hΔ, one_mul])
    have hpow' : v (C.u : K) ^ 12 = 1 := inv_eq_one.mp (by rw [← inv_pow]; exact hpow)
    rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
    · exfalso
      have : v (C.u : K) ^ 12 < 1 ^ 12 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have : (1 : WithZero (Multiplicative ℤ)) ^ 12 < v (C.u : K) ^ 12 :=
        pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
  obtain ⟨uR, huR⟩ := (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mp hu
  obtain ⟨hr, hs, ht⟩ := val_rst_le_one_of_isIntegral (R := R) (W := W) (C := C) hu
  obtain ⟨rR, hrR⟩ := (val_le_one_iff_mem_range (R := R) C.r).mp hr
  obtain ⟨sR, hsR⟩ := (val_le_one_iff_mem_range (R := R) C.s).mp hs
  obtain ⟨tR, htR⟩ := (val_le_one_iff_mem_range (R := R) C.t).mp ht
  refine ⟨⟨uR, rR, sR, tR⟩, ?_⟩
  ext
  · exact huR
  · exact hrR
  · exact hsR
  · exact htR

private lemma card_point_variableChange_eq {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hns : ∀ (C : VariableChange F) (W : WeierstrassCurve F) (x y : F),
      (C • W).toAffine.Nonsingular x y →
        W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
    intro C W x y h
    rw [WeierstrassCurve.Affine.nonsingular_iff_variableChange] at h ⊢
    set W0 := VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) • W
    set D : VariableChange F := ⟨C.u, 0, C.s, 0⟩
    have hcomp : VariableChange.mk 1 x 0 y * C = D *
        VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
      ext <;> simp [D, VariableChange.mul_def] <;> ring
    have hsmul : VariableChange.mk 1 x 0 y • (C • W) = D • W0 := by
      rw [← mul_smul, hcomp, mul_smul]
    rw [hsmul] at h
    rw [WeierstrassCurve.Affine.nonsingular_zero] at h ⊢
    simp only [D, variableChange_a₆, variableChange_a₃, variableChange_a₄, zero_mul, mul_zero,
      add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] at h
    have hu0 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := C.u⁻¹.ne_zero
    have ha6 : W0.a₆ = 0 := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero 6 hu0)
    refine ⟨ha6, ?_⟩
    rcases h.2 with ha3 | ha4
    · left
      intro h0
      exact ha3 (by rw [h0, mul_zero])
    · by_cases h3 : W0.a₃ = 0
      · right
        intro h4
        exact ha4 (by rw [h3, h4]; ring)
      · exact Or.inl h3
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (hns C W x y h)
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (by
            have h' := hns C⁻¹ (C • W) x y (by simpa [inv_smul_smul] using h)
            exact h')
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring }

private lemma splitPoly_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    let Q (E : WeierstrassCurve F) : Polynomial F :=
      Polynomial.C E.c₄ * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * E.c₄) * Polynomial.X -
        Polynomial.C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)
    Q (C • W) = Polynomial.C ((C.u⁻¹ : Fˣ) ^ 6 : F) *
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) := by
  intro Q
  have hcomp :
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) =
      Polynomial.C (W.c₄ * (C.u : F) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) * Polynomial.X +
      Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [Q, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp, map_add, map_sub, map_mul,
      map_pow, map_ofNat, Polynomial.ofNat_comp]
    ring
  rw [hcomp]
  have hrhs :
      Polynomial.C ((C.u⁻¹ : Fˣ) ^ 6 : F) *
        (Polynomial.C (W.c₄ * (C.u : F) ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) * Polynomial.X +
        Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
          (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄))) =
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2)) * Polynomial.X ^ 2 +
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F)))) *
        Polynomial.X +
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄))) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hrhs]
  have h0 : -((54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [b₂, b₄, b₆, c₄, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
    ring
  have h1 : (C • W).a₁ * (C • W).c₄ =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) := by
    simp only [variableChange_a₁, variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
    ring
  have h2 : (C • W).c₄ = ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2) := by
    simp only [variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
  have hQ : Q (C • W) =
      Polynomial.C ((C • W).c₄) * Polynomial.X ^ 2 +
      Polynomial.C ((C • W).a₁ * (C • W).c₄) * Polynomial.X +
      Polynomial.C (-(54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) := by
    simp only [Q, map_neg, sub_eq_add_neg]
  rw [hQ, h0, h1, h2]

private lemma localPolynomial_eq_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    letI q : ℤ := Nat.card (ResidueField R)
    letI a₁ : ℤ := q + 1 - (Nat.card (W.reduction R).toAffine.Point)
    letI a₂ : ℤ := q + 1 - (Nat.card ((C • W).reduction R).toAffine.Point)
    (if W.HasGoodReduction R then 1 - Polynomial.C a₁ * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if W.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) =
    (if (C • W).HasGoodReduction R then 1 - Polynomial.C a₂ * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if (C • W).HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if (C • W).HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) := by
  obtain ⟨CR, hCR⟩ := exists_integral_variableChange_of_isMinimal (R := R) (W := W) (C := C)
  have hIM : integralModel R (C • W) = CR • integralModel R W := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (integralModel R (C • W))⁄K = (CR • integralModel R W).map (algebraMap R K)
    rw [baseChange_integralModel_eq, ← WeierstrassCurve.map_variableChange, hCR]
    exact congrArg (C • ·) (baseChange_integralModel_eq R W).symm
  set Cκ : VariableChange (ResidueField R) := CR.map (residue R)
  have hred : (C • W).reduction R = Cκ • W.reduction R := by
    simp only [reduction, hIM, ← WeierstrassCurve.map_variableChange, Cκ]
  have hcard : Nat.card ((C • W).reduction R).toAffine.Point = Nat.card (W.reduction R).toAffine.Point := by
    rw [hred]
    exact card_point_variableChange_eq (W.reduction R) Cκ
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 :=
    (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mpr ⟨CR.u, congrArg (fun D => (D.u : K)) hCR⟩
  have hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hc4 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).c₄ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄ := by
    rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hgood : W.HasGoodReduction R ↔ (C • W).HasGoodReduction R := by
    simp only [hasGoodReduction_iff, hW, hCW, true_and, hΔ]
  have hmult : W.HasMultiplicativeReduction R ↔ (C • W).HasMultiplicativeReduction R := by
    simp only [hasMultiplicativeReduction_iff, hW, hCW, true_and, hΔ, hc4]
  have hsplit : W.HasSplitMultiplicativeReduction R ↔ (C • W).HasSplitMultiplicativeReduction R := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ => ?_
    have hmap : ∀ E : WeierstrassCurve R,
        Polynomial.map (algebraMap R (ResidueField R))
          (Polynomial.C E.c₄ * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * E.c₄) * Polynomial.X -
            Polynomial.C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)) =
        Polynomial.C (E.map (residue R)).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((E.map (residue R)).a₁ * (E.map (residue R)).c₄) * Polynomial.X -
          Polynomial.C (54 * (E.map (residue R)).b₆ -
            3 * (E.map (residue R)).b₂ * (E.map (residue R)).b₄ +
            (E.map (residue R)).a₂ * (E.map (residue R)).c₄) := by
      intro E
      have hres : algebraMap R (ResidueField R) = residue R := rfl
      rw [hres]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_sub, map_add, map_mul,
        map_ofNat, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_c₄]
    rw [hmap, hmap]
    change Polynomial.Splits _ ↔ Polynomial.Splits _
    have hpoly := splitPoly_variableChange (W.reduction R) Cκ
    have hred' : (integralModel R (C • W)).map (residue R) = Cκ • (integralModel R W).map (residue R) := hred
    rw [hred']
    dsimp only [reduction] at hpoly
    rw [hpoly]
    have hdeg_lin : ∀ a b : ResidueField R,
        (Polynomial.C a * Polynomial.X + Polynomial.C b).degree ≤ 1 := fun a b => by
      have h1 : (Polynomial.C a * Polynomial.X).degree ≤ 1 :=
        (Polynomial.degree_mul_le _ _).trans <| by
          have hC : (Polynomial.C a).degree ≤ 0 := Polynomial.degree_C_le
          have hX : (Polynomial.X : Polynomial (ResidueField R)).degree ≤ 1 := Polynomial.degree_X_le
          simpa using add_le_add hC hX
      exact (Polynomial.degree_add_le _ _).trans
        (max_le h1 (Polynomial.degree_C_le.trans (by norm_num)))
    constructor
    · intro hs
      have h1 := Polynomial.Splits.comp_of_degree_le_one hs
        (hdeg_lin (Cκ.u : ResidueField R) Cκ.s)
      exact (Polynomial.Splits.C _).mul h1
    · intro hs
      have h1 : (Polynomial.C (W.reduction R).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((W.reduction R).a₁ * (W.reduction R).c₄) * Polynomial.X -
            Polynomial.C (54 * (W.reduction R).b₆ - 3 * (W.reduction R).b₂ * (W.reduction R).b₄ +
              (W.reduction R).a₂ * (W.reduction R).c₄)).comp
            (Polynomial.C (Cκ.u : ResidueField R) * Polynomial.X + Polynomial.C Cκ.s) |>.Splits := by
        have hmul := (Polynomial.Splits.C ((Cκ.u : ResidueField R) ^ 6)).mul hs
        have hcancel : Polynomial.C ((Cκ.u : ResidueField R) ^ 6) *
            Polynomial.C ((Cκ.u⁻¹ : (ResidueField R)ˣ) ^ 6 : ResidueField R) = 1 := by
          rw [← Polynomial.C_mul, ← mul_pow, Cκ.u.mul_inv, one_pow, map_one]
        rwa [← mul_assoc, hcancel, one_mul] at hmul
      have hinv := Polynomial.Splits.comp_of_degree_le_one h1
        (hdeg_lin ((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R)
          (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s))
      have hcancel : (Polynomial.C (Cκ.u : ResidueField R) * Polynomial.X + Polynomial.C Cκ.s).comp
          (Polynomial.C ((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Polynomial.X +
            Polynomial.C (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s)) =
          Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        have hu' : (Cκ.u : ResidueField R) * (Cκ.u⁻¹ : (ResidueField R)ˣ) = 1 := Cκ.u.mul_inv
        rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, hu', map_one, one_mul, ← Polynomial.C_mul]
        have : (Cκ.u : ResidueField R) * (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s) +
            Cκ.s = 0 := by linear_combination -Cκ.s * hu'
        rw [add_assoc, ← Polynomial.C_add, this, map_zero, add_zero]
      rwa [Polynomial.comp_assoc, hcancel, Polynomial.comp_X] at hinv
  simp only [hgood, hsplit, hmult, hcard]

end MinimalInvariance

private noncomputable def residueFieldEquiv (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+*
      ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ) :=
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  letI : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  rw [Nat.card_congr (residueFieldEquiv v).toEquiv, Nat.card_zmod]

private lemma northcott_residueField_card :
    Northcott (fun v : HeightOneSpectrum (RingOfIntegers ℚ) =>
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  refine ⟨fun B => ?_⟩
  have hinj : Function.Injective (fun v : HeightOneSpectrum (RingOfIntegers ℚ) =>
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
    intro v₁ v₂ h
    dsimp only at h
    rw [residueField_card_eq_prime, residueField_card_eq_prime] at h
    exact (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).injective (Subtype.ext h)
  exact (Set.finite_Iic B).preimage (hinj.injOn)

private lemma localPolynomial_coeff_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

private lemma localPowerSeries_constantCoeff {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : ((W.localPolynomial R : PowerSeries ℤ)).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hmul : (W.localPolynomial R : PowerSeries ℤ) *
      PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

private lemma localPowerSeries_coeff_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).coeff 1 = -((W.localPolynomial R).coeff 1) := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : ((W.localPolynomial R : PowerSeries ℤ)).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hmul : (W.localPolynomial R : PowerSeries ℤ) *
      PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hq0 : (PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1).constantCoeff = 1 :=
    localPowerSeries_constantCoeff W
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ] at hc1
  simp [PowerSeries.coeff_one, PowerSeries.coeff_zero_eq_constantCoeff,
    localPolynomial_coeff_zero W, hq0] at hc1
  linarith

private lemma LFunction_apply_prime (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) :
    let v : HeightOneSpectrum (RingOfIntegers ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp⟩
    E.LFunction p =
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)).coeff 1 := by
  intro v
  let q : HeightOneSpectrum (RingOfIntegers ℚ) → ℕ :=
    fun w => Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))
  let ps : HeightOneSpectrum (RingOfIntegers ℚ) → PowerSeries ℤ :=
    fun w => (E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ)
  let F : HeightOneSpectrum (RingOfIntegers ℚ) → ArithmeticFunction ℤ :=
    fun w => ArithmeticFunction.ofPowerSeries (q w) (ps w)
  have : Northcott q := northcott_residueField_card
  have hconst : ∀ w, (ps w).constantCoeff = 1 := fun w => localPowerSeries_constantCoeff _
  have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q ps hconst p
  rw [Filter.eventually_atTop] at htend
  obtain ⟨s₀, hs₀⟩ := htend
  let s : Finset (HeightOneSpectrum (RingOfIntegers ℚ)) := insert v s₀
  have hEq : (∏ w ∈ s, F w) p = E.LFunction p := hs₀ s (Finset.subset_insert v s₀)
  rw [← hEq]
  have hv_mem : v ∈ s := Finset.mem_insert_self v s₀
  rw [← Finset.mul_prod_erase s F hv_mem]
  have hqv : q v = p := by
    let p' : Nat.Primes := ⟨p, hp⟩
    dsimp only [q]
    rw [residueField_card_eq_prime]
    change ((Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ))
      ((Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm p') : ℕ) = p
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).apply_symm_apply p']
  have hF_one : ∀ w, F w 1 = 1 := by
    intro w
    have hqw : 1 < q w := by
      dsimp only [q]
      rw [residueField_card_eq_prime]
      exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
    change (ArithmeticFunction.ofPowerSeries (q w) (ps w)) ((q w) ^ 0) = 1
    rw [ArithmeticFunction.ofPowerSeries_apply hqw, (Nat.pow_right_injective hqw).extend_apply,
      PowerSeries.coeff_zero_eq_constantCoeff, hconst w]
  have hF_ne_p : ∀ w, w ≠ v → F w p = 0 := by
    intro w hw
    have hqw_prime : (q w).Prime := by
      dsimp only [q]
      rw [residueField_card_eq_prime]
      exact (Rat.HeightOneSpectrum.primesEquiv w).2
    have hqw_ne : q w ≠ p := by
      intro heq
      apply hw
      rw [← hqv] at heq
      dsimp only [q] at heq
      rw [residueField_card_eq_prime, residueField_card_eq_prime] at heq
      exact (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).injective (Subtype.ext heq)
    have hnot : ¬ ∃ k : ℕ, (q w) ^ k = p := by
      rintro ⟨k, hk⟩
      rcases k with _ | k
      · simp at hk
        exact hp.ne_one hk.symm
      · have hdvd : q w ∣ p := ⟨(q w) ^ k, by rw [← hk, pow_succ']⟩
        exact hqw_ne ((Nat.prime_dvd_prime_iff_eq hqw_prime hp).mp hdvd)
    rw [ArithmeticFunction.ofPowerSeries_apply hqw_prime.one_lt, Function.extend_apply' _ _ _ hnot]
    rfl
  have hprod_rest : ∀ t : Finset (HeightOneSpectrum (RingOfIntegers ℚ)), v ∉ t →
      (∏ w ∈ t, F w) 1 = 1 ∧ (∏ w ∈ t, F w) p = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp [hp.ne_one]
    | @insert a t hat ih =>
      intro hv_not
      have ha_ne : a ≠ v := fun h => hv_not (h ▸ Finset.mem_insert_self a t)
      have hv_not_t : v ∉ t := fun h => hv_not (Finset.mem_insert_of_mem h)
      obtain ⟨ht1, htp⟩ := ih hv_not_t
      rw [Finset.prod_insert hat]
      constructor
      · rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
          hF_one a, ht1, mul_one]
      · rw [ArithmeticFunction.mul_apply]
        refine Finset.sum_eq_zero fun x hx => ?_
        obtain ⟨hxmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have hx1_dvd : x.1 ∣ p := ⟨x.2, hxmul.symm⟩
        rcases hp.eq_one_or_self_of_dvd x.1 hx1_dvd with h1 | hp'
        · have hx2 : x.2 = p := by simpa [h1] using hxmul
          rw [hx2, htp, mul_zero]
        · rw [hp', hF_ne_p a ha_ne, zero_mul]
  obtain ⟨hrest1, hrestp⟩ := hprod_rest (s.erase v) (Finset.notMem_erase v s)
  rw [ArithmeticFunction.mul_apply]
  rw [Finset.sum_eq_single (p, 1)]
  · rw [hrest1, mul_one]
    have hqv_gt : 1 < q v := hqv.symm ▸ hp.one_lt
    have hp1 : (q v) ^ 1 = p := by rw [pow_one, hqv]
    rw [← hp1, ArithmeticFunction.ofPowerSeries_apply hqv_gt,
      (Nat.pow_right_injective hqv_gt).extend_apply]
  · intro x hx hne
    obtain ⟨hxmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1_dvd : x.1 ∣ p := ⟨x.2, hxmul.symm⟩
    rcases hp.eq_one_or_self_of_dvd x.1 hx1_dvd with h1 | hp'
    · have hx2 : x.2 = p := by simpa [h1] using hxmul
      rw [hx2, hrestp, mul_zero]
    · have hx2 : x.2 = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [hp'] using hxmul)
      exact (hne (Prod.ext hp' hx2)).elim
  · intro hnot
    exact (hnot (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one p, hp.ne_zero⟩)).elim

private lemma card_point_map_equiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (W : WeierstrassCurve F₁) (e : F₁ ≃+* F₂) :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) <| by
            have hx : e.toRingHom (e.symm x) = x := e.apply_symm_apply x
            have hy : e.toRingHom (e.symm y) = y := e.apply_symm_apply y
            rw [← hx, ← hy] at h
            exact (WeierstrassCurve.Affine.map_nonsingular (W := W.toAffine)
              e.injective (e.symm x) (e.symm y)).mp h
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e x) (e y) <|
            (WeierstrassCurve.Affine.map_nonsingular (W := W.toAffine) e.injective x y).mpr h
      left_inv := fun P => by cases P <;> simp [e.apply_symm_apply]
      right_inv := fun P => by cases P <;> simp [e.symm_apply_apply] }

private lemma eval_LFunction_prime_of_semistable (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hcop : IsCoprime W.c₄ W.Δ) {p : ℕ} (hp : p.Prime) :
    (W.baseChange ℚ).LFunction p =
      if (p : ℤ) ∣ W.Δ then
        if Polynomial.Splits
          ((Polynomial.C W.c₄ * Polynomial.X ^ 2 +
            Polynomial.C (W.a₁ * W.c₄) * Polynomial.X -
            Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).map
            (Int.castRingHom (ZMod p)))
        then (1 : ℤ) else -1
      else
        (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := by
  let p' : Nat.Primes := ⟨p, hp⟩
  let v : HeightOneSpectrum (RingOfIntegers ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm p'
  let K := v.adicCompletion ℚ
  let R := v.adicCompletionIntegers ℚ
  let W_v : WeierstrassCurve K := (W.baseChange ℚ).baseChange K
  have hpeq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
    dsimp only [v]
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).apply_symm_apply p']
  have hq : Nat.card (ResidueField R) = p := by
    rw [residueField_card_eq_prime, hpeq]
  have : Fact p.Prime := ⟨hp⟩
  let e : ResidueField R ≃+* ZMod p := (residueFieldEquiv v).trans (ZMod.ringEquivCongr hpeq)
  have hcomp_int : e.toRingHom.comp ((residue R).comp (algebraMap ℤ R)) = Int.castRingHom (ZMod p) :=
    RingHom.ext_int _ _
  have hcomp_K : (algebraMap R K).comp (algebraMap ℤ R) = algebraMap ℤ K :=
    RingHom.ext_int _ _
  have hcomp_QK : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K :=
    RingHom.ext_int _ _
  have hWv_map : W_v = (W.map (algebraMap ℤ R)).baseChange K := by
    dsimp only [W_v, WeierstrassCurve.baseChange]
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, hcomp_K, hcomp_QK]
  have hWv_int : IsIntegral R W_v := ⟨⟨W.map (algebraMap ℤ R), hWv_map⟩⟩
  have hIM : integralModel R W_v = W.map (algebraMap ℤ R) := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (integralModel R W_v)⁄K = (W.map (algebraMap ℤ R))⁄K
    rw [baseChange_integralModel_eq, hWv_map]
  have hWv_Δ : W_v.Δ = algebraMap ℤ K W.Δ := by
    rw [hWv_map, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomp_K,
      WeierstrassCurve.map_Δ]
  have hWv_c4 : W_v.c₄ = algebraMap ℤ K W.c₄ := by
    rw [hWv_map, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomp_K,
      WeierstrassCurve.map_c₄]
  have hWv_ell : W_v.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, hWv_Δ]
    intro h0
    have hq0 : (algebraMap ℚ K) (W.Δ : ℚ) = 0 := by
      simpa [← hcomp_QK, RingHom.comp_apply] using h0
    have hq0' : (W.Δ : ℚ) = 0 := (RingHom.injective (algebraMap ℚ K)) (by simpa using hq0)
    exact hΔ (Int.cast_eq_zero.mp hq0')
  set val := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hval_le : ∀ n : ℤ, val (algebraMap ℤ K n) ≤ 1 := fun n => by
    have : algebraMap ℤ K n = algebraMap R K (algebraMap ℤ R n) :=
      (RingHom.congr_fun hcomp_K n).symm
    rw [this]
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
  have hval_lt_iff : ∀ n : ℤ, val (algebraMap ℤ K n) < 1 ↔ (p : ℤ) ∣ n := by
    intro n
    have h1 : algebraMap ℤ K n = algebraMap R K (algebraMap ℤ R n) :=
      (RingHom.congr_fun hcomp_K n).symm
    rw [h1, valuation_lt_one_iff_mem]
    change (algebraMap ℤ R) n ∈ IsLocalRing.maximalIdeal R ↔ (p : ℤ) ∣ n
    rw [← IsLocalRing.residue_eq_zero_iff, ← map_eq_zero_iff e.toRingHom e.injective]
    have h2 : e.toRingHom (residue R (algebraMap ℤ R n)) = (n : ZMod p) :=
      RingHom.congr_fun hcomp_int n
    rw [h2, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hval_eq_one_iff : ∀ n : ℤ, val (algebraMap ℤ K n) = 1 ↔ ¬ ((p : ℤ) ∣ n) := by
    intro n
    rw [← hval_lt_iff n]
    exact (hval_le n).ge_iff_eq.symm.trans not_lt.symm
  have hnot_both : ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ) := by
    rintro ⟨h1, h2⟩
    have hd1 : (p : ℤ) ∣ 1 := hcop.isUnit_of_dvd' h1 h2 |>.dvd
    have : p ∣ 1 := Int.ofNat_dvd.mp hd1
    exact hp.not_dvd_one this
  have hWv_min : IsMinimal R W_v := by
    refine ⟨⟨by simpa only [one_smul] using hWv_int, ?_⟩⟩
    intro C hC _
    have : IsIntegral R (C • W_v) := hC
    change (valuation_Δ_aux R (C • W_v) : WithZero (Multiplicative ℤ)) ≤
      (valuation_Δ_aux R ((1 : VariableChange K) • W_v) : WithZero (Multiplicative ℤ))
    rw [one_smul, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral]
    change val (C • W_v).Δ ≤ val W_v.Δ
    by_cases hpΔ : (p : ℤ) ∣ W.Δ
    · have hpc4 : ¬ ((p : ℤ) ∣ W.c₄) := fun h => hnot_both ⟨h, hpΔ⟩
      have hvc4 : val W_v.c₄ = 1 := by rw [hWv_c4]; exact (hval_eq_one_iff W.c₄).mpr hpc4
      have hCc4_le : val (C • W_v).c₄ ≤ 1 :=
        (val_le_one_iff_mem_range (R := R) (C • W_v).c₄).mpr
          ⟨(integralModel R (C • W_v)).c₄, integralModel_c₄_eq R (C • W_v)⟩
      rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, hvc4, mul_one] at hCc4_le
      have huinv_le : val (C.u : K)⁻¹ ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have : (1 : WithZero (Multiplicative ℤ)) ^ 4 < val (C.u : K)⁻¹ ^ 4 :=
          pow_lt_pow_left₀ hgt zero_le (by norm_num)
        rw [one_pow] at this
        exact not_lt_of_ge hCc4_le this
      rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow]
      calc val (C.u : K)⁻¹ ^ 12 * val W_v.Δ
          ≤ 1 ^ 12 * val W_v.Δ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le huinv_le 12) zero_le
        _ = val W_v.Δ := by simp
    · have hvΔ : val W_v.Δ = 1 := by rw [hWv_Δ]; exact (hval_eq_one_iff W.Δ).mpr hpΔ
      rw [hvΔ]
      obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (C • W_v)
      rw [← hr]
      exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) r
  rw [LFunction_apply_prime (W.baseChange ℚ) hp, localPowerSeries_coeff_one]
  have hpoly_eq : W_v.localPolynomial R =
      if W_v.HasGoodReduction R then
        1 - Polynomial.C ((p : ℤ) + 1 - (Nat.card (W_v.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
          Polynomial.C (p : ℤ) * Polynomial.X ^ 2
      else if W_v.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W_v.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1 := by
    unfold WeierstrassCurve.localPolynomial
    have hmin_eq := localPolynomial_eq_of_isMinimal (R := R) (W := W_v)
      (C := (W_v.exists_isMinimal R).choose) (hE := hWv_ell) (hW := hWv_min)
      (hCW := (W_v.exists_isMinimal R).choose_spec)
    dsimp only [WeierstrassCurve.minimal] at hmin_eq ⊢
    simp only [hq] at hmin_eq ⊢
    convert hmin_eq.symm
    all_goals rfl
  rw [hpoly_eq]
  have hred_map : (W_v.reduction R).map e.toRingHom = W.map (Int.castRingHom (ZMod p)) := by
    simp only [WeierstrassCurve.reduction, hIM, WeierstrassCurve.map_map]
    congr 1
  have hcard : Nat.card (W_v.reduction R).toAffine.Point =
      Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
    rw [← hred_map]
    exact (card_point_map_equiv (W_v.reduction R) e).symm
  have hgood_iff : W_v.HasGoodReduction R ↔ ¬ ((p : ℤ) ∣ W.Δ) := by
    rw [hasGoodReduction_iff, hWv_Δ]
    simp only [hWv_min, true_and]
    exact hval_eq_one_iff W.Δ
  have hmult_iff : W_v.HasMultiplicativeReduction R ↔ (p : ℤ) ∣ W.Δ := by
    rw [hasMultiplicativeReduction_iff, hWv_Δ, hWv_c4]
    simp only [hWv_min, true_and]
    change val (algebraMap ℤ K W.Δ) < 1 ∧ val (algebraMap ℤ K W.c₄) = 1 ↔ (p : ℤ) ∣ W.Δ
    rw [hval_lt_iff, hval_eq_one_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hc => hnot_both ⟨hc, h⟩⟩⟩
  have hsplit_iff : W_v.HasSplitMultiplicativeReduction R ↔
      (p : ℤ) ∣ W.Δ ∧ Polynomial.Splits
        ((Polynomial.C W.c₄ * Polynomial.X ^ 2 +
          Polynomial.C (W.a₁ * W.c₄) * Polynomial.X -
          Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).map
          (Int.castRingHom (ZMod p))) := by
    have hpoly_map :
        ((Polynomial.C W.c₄ * Polynomial.X ^ 2 +
          Polynomial.C (W.a₁ * W.c₄) * Polynomial.X -
          Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).map
          (Int.castRingHom (ZMod p))) =
        Polynomial.map e.toRingHom (Polynomial.map (algebraMap R (ResidueField R))
          (Polynomial.C (integralModel R W_v).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((integralModel R W_v).a₁ * (integralModel R W_v).c₄) * Polynomial.X -
            Polynomial.C (54 * (integralModel R W_v).b₆ -
              3 * (integralModel R W_v).b₂ * (integralModel R W_v).b₄ +
              (integralModel R W_v).a₂ * (integralModel R W_v).c₄))) := by
      have hres : algebraMap R (ResidueField R) = residue R := rfl
      rw [hres, hIM, ← hcomp_int]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_sub, map_add, map_mul,
        map_ofNat, RingHom.comp_apply, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
        WeierstrassCurve.map_c₄]
    rw [hasSplitMultiplicativeReduction_iff]
    constructor
    · rintro ⟨hm, hs⟩
      refine ⟨hmult_iff.mp hm, ?_⟩
      rw [hpoly_map]
      exact hs.map e.toRingHom
    · rintro ⟨hd, hs⟩
      refine ⟨hmult_iff.mpr hd, ?_⟩
      rw [hpoly_map] at hs
      have h1 := hs.map e.symm.toRingHom
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := by ext x; simp
      rwa [Polynomial.map_map, hcomp, Polynomial.map_id] at h1
  by_cases hpΔ : (p : ℤ) ∣ W.Δ
  · have hngood : ¬ W_v.HasGoodReduction R := fun h => (hgood_iff.mp h) hpΔ
    have hmult : W_v.HasMultiplicativeReduction R := hmult_iff.mpr hpΔ
    simp only [hpΔ, hngood, hmult, ↓reduceIte, hsplit_iff, true_and]
    split_ifs <;> simp [Polynomial.coeff_one]
  · have hgood : W_v.HasGoodReduction R := hgood_iff.mpr hpΔ
    simp only [hpΔ, hgood, hcard, ↓reduceIte, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_one, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    norm_num

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro W hΔ hcop p hp
  exact OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.eval_LFunction_prime_of_semistable
    W hΔ hcop hp
