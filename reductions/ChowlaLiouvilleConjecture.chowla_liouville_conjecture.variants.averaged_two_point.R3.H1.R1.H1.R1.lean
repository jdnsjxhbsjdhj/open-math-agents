import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Major arcs reduced to exact rational frequencies (Matomaki, Radziwill and Tao,
arXiv:1503.05121, proof of Theorem 1.3).

A major-arc frequency is `α = a/q + β` with `1 ≤ q ≤ Q` and `|β| ≤ Q/L`.
Summation by parts against `e(β r)` bounds the twisted short sum by the
prefix sums of `f(v+r+1) e(a r / q)` of every length `k ≤ L`, with a loss
factor `1 + 2 π Q`. The rational-frequency estimate is then split by `q`.

* `H1` (frequency zero, `q = 1`): short sums of a non-pretentious
  multiplicative function are small on average (Matomaki-Radziwill).
* `H2` (rational frequencies `a/q` with `2 ≤ q ≤ Q`): the same for the
  twists by `e(a n / q)` (Matomaki-Radziwill in arithmetic progressions).
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1

open Finset Filter Topology
open scoped ComplexConjugate

/-- Frequency zero: prefix short sums of non-pretentious multiplicative functions. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℝ, ∃ M : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ L : ℕ, M ≤ L → L ≤ X → ∀ f : ℕ → ℂ,
    (∀ n, ‖f n‖ ≤ 1) → (∀ a b, f (a*b) = f a * f b) →
    (∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1/125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
      K ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (f p * conj (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) →
    ∀ k : ℕ, k ≤ L →
      (∑ v ∈ range X, ‖∑ r ∈ range k, f (v+r+1)‖) ≤ e * (L : ℝ) * (X : ℝ)

/-- Rational frequencies `a/q`, `2 ≤ q ≤ Q`: prefix short sums of the additive twists. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∀ Q : ℕ, ∃ K : ℝ, ∃ M : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ L : ℕ, M ≤ L → L ≤ X → ∀ f : ℕ → ℂ,
    (∀ n, ‖f n‖ ≤ 1) → (∀ a b, f (a*b) = f a * f b) →
    (∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1/125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
      K ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (f p * conj (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) →
    ∀ q : ℕ, 2 ≤ q → q ≤ Q → ∀ a : ℤ, ∀ k : ℕ, k ≤ L →
      (∑ v ∈ range X, ‖∑ r ∈ range k,
        f (v+r+1) * Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * r : ℝ) * Complex.I)‖) ≤
        e * (L : ℝ) * (X : ℝ)

/-- Summation by parts against `exp (i θ r)`. -/
theorem abel_bound (g : ℕ → ℂ) (θ : ℝ) (L : ℕ) :
    ‖∑ r ∈ range L, g r * Complex.exp ((θ * r : ℝ) * Complex.I)‖ ≤
      ‖∑ r ∈ range L, g r‖ + |θ| * ∑ i ∈ range L, ‖∑ r ∈ range (i+1), g r‖ := by
  set w : ℕ → ℂ := fun r => Complex.exp ((θ * r : ℝ) * Complex.I) with hw
  have hw1 : ∀ r, ‖w r‖ = 1 := fun r => by
    simp only [hw]
    exact Complex.norm_exp_ofReal_mul_I _
  have hwd : ∀ r, ‖w (r+1) - w r‖ ≤ |θ| := by
    intro r
    have hmul : w (r+1) = w r * Complex.exp (Complex.I * (θ : ℂ)) := by
      simp only [hw, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hmul, ← mul_sub_one, norm_mul, hw1, one_mul]
    simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  have hparts := Finset.sum_range_by_parts w g L
  have hlhs : (∑ r ∈ range L, g r * Complex.exp ((θ * r : ℝ) * Complex.I)) =
      ∑ i ∈ range L, w i • g i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, smul_eq_mul]
    ring
  rw [hlhs, hparts]
  have hsub : (∑ i ∈ range (L - 1), ‖∑ r ∈ range (i+1), g r‖) ≤
      ∑ i ∈ range L, ‖∑ r ∈ range (i+1), g r‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.sub_le L 1))
      (fun _ _ _ => norm_nonneg _)
  calc ‖w (L - 1) • (∑ i ∈ range L, g i) -
        ∑ i ∈ range (L - 1), (w (i + 1) - w i) • ∑ j ∈ range (i + 1), g j‖
      ≤ ‖w (L - 1) • (∑ i ∈ range L, g i)‖ +
        ‖∑ i ∈ range (L - 1), (w (i + 1) - w i) • ∑ j ∈ range (i + 1), g j‖ :=
        norm_sub_le _ _
    _ ≤ ‖∑ i ∈ range L, g i‖ +
        ∑ i ∈ range (L - 1), |θ| * ‖∑ j ∈ range (i + 1), g j‖ := by
        gcongr
        · rw [norm_smul, hw1, one_mul]
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hwd i) (norm_nonneg _)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1.H1 := by
  intro h1 h2 e he Q
  set c : ℝ := 1 + 2 * Real.pi * Q with hc
  have hcpos : 0 < c := by positivity
  set e' : ℝ := e / c with he'
  have he'pos : 0 < e' := div_pos he hcpos
  obtain ⟨K1, M1, hx1⟩ := h1 e' he'pos
  obtain ⟨K2, M2, hx2⟩ := h2 e' he'pos Q
  refine ⟨max K1 K2, max (max M1 M2) 1, ?_⟩
  filter_upwards [hx1, hx2] with X hX1 hX2
  intro L hL hLX f hf hmul hK α hα
  obtain ⟨q, hq0, hqQ, a, ha⟩ := hα
  have hM1 : M1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hM2 : M2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hK1 := fun q hq hql χ t ht => le_trans (le_max_left K1 K2) (hK q hq hql χ t ht)
  have hK2 := fun q hq hql χ t ht => le_trans (le_max_right K1 K2) (hK q hq hql χ t ht)
  -- rational-frequency prefix bound for this q, a
  have hrat : ∀ k : ℕ, k ≤ L →
      (∑ v ∈ range X, ‖∑ r ∈ range k,
        f (v+r+1) * Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * r : ℝ) * Complex.I)‖) ≤
        e' * (L : ℝ) * (X : ℝ) := by
    intro k hk
    rcases Nat.lt_or_ge q 2 with hq | hq
    · have hq1 : q = 1 := by omega
      subst hq1
      have hone : ∀ r : ℕ, Complex.exp ((2 * Real.pi * ((a : ℝ) / ((1 : ℕ) : ℝ)) * r : ℝ) *
          Complex.I) = 1 := by
        intro r
        have : (((2 * Real.pi * ((a : ℝ) / ((1 : ℕ) : ℝ)) * r : ℝ)) : ℂ) * Complex.I =
            ((a * r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      simp only [hone, mul_one]
      exact hX1 L hM1 hLX f hf hmul hK1 k hk
    · exact hX2 L hM2 hLX f hf hmul hK2 q hq hqQ a k hk
  -- the perturbation
  set β : ℝ := α - (a : ℝ) / (q : ℝ) with hβ
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL1
  have hβL : |2 * Real.pi * β| * (L : ℝ) ≤ 2 * Real.pi * Q := by
    have hb : |β| = |(q : ℝ) * α - a| / q := by
      rw [hβ, ← abs_of_pos hqR, ← abs_div, abs_of_pos hqR]
      congr 1
      field_simp
    have hb2 : |β| * (L : ℝ) ≤ Q := by
      rw [hb]
      have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq0
      have hle : |(q : ℝ) * α - a| / q ≤ |(q : ℝ) * α - a| :=
        div_le_self (abs_nonneg _) h1q
      have : |(q : ℝ) * α - a| * L ≤ Q := by
        have := mul_le_mul_of_nonneg_right ha hLR.le
        rwa [div_mul_cancel₀ _ hLR.ne'] at this
      nlinarith [abs_nonneg ((q : ℝ) * α - a)]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hsplit : ∀ v : ℕ, (∑ r ∈ range L,
      f (v+r+1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)) =
      ∑ r ∈ range L, (f (v+r+1) *
        Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * r : ℝ) * Complex.I)) *
        Complex.exp (((2 * Real.pi * β) * r : ℝ) * Complex.I) := by
    intro v
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc (f (v+r+1)), ← Complex.exp_add]
    congr 2
    rw [hβ]
    push_cast
    ring
  have hv : ∀ v : ℕ, ‖∑ r ∈ range L,
      f (v+r+1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ ≤
      ‖∑ r ∈ range L, f (v+r+1) *
        Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * r : ℝ) * Complex.I)‖ +
      |2 * Real.pi * β| * ∑ i ∈ range L, ‖∑ r ∈ range (i+1), f (v+r+1) *
        Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * r : ℝ) * Complex.I)‖ := by
    intro v
    rw [hsplit v]
    exact abel_bound _ _ L
  have hsumi : (∑ i ∈ range L, ∑ v ∈ range X, ‖∑ r ∈ range (i+1), f (v+r+1) *
        Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * r : ℝ) * Complex.I)‖) ≤
      (L : ℝ) * (e' * (L : ℝ) * (X : ℝ)) := by
    have := Finset.sum_le_sum (s := range L) fun i hi => hrat (i+1)
      (by have := Finset.mem_range.mp hi; omega)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
  calc (∑ v ∈ range X, ‖∑ r ∈ range L,
        f (v+r+1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖)
      ≤ ∑ v ∈ range X, (‖∑ r ∈ range L, f (v+r+1) *
        Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * r : ℝ) * Complex.I)‖ +
      |2 * Real.pi * β| * ∑ i ∈ range L, ‖∑ r ∈ range (i+1), f (v+r+1) *
        Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * r : ℝ) * Complex.I)‖) :=
        Finset.sum_le_sum fun v _ => hv v
    _ = (∑ v ∈ range X, ‖∑ r ∈ range L, f (v+r+1) *
        Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * r : ℝ) * Complex.I)‖) +
      |2 * Real.pi * β| * ∑ i ∈ range L, ∑ v ∈ range X, ‖∑ r ∈ range (i+1), f (v+r+1) *
        Complex.exp ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) * r : ℝ) * Complex.I)‖ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ e' * (L : ℝ) * (X : ℝ) + |2 * Real.pi * β| * ((L : ℝ) * (e' * (L : ℝ) * (X : ℝ))) := by
        gcongr
        exact hrat L le_rfl
    _ = (1 + |2 * Real.pi * β| * (L : ℝ)) * (e' * (L : ℝ) * (X : ℝ)) := by ring
    _ ≤ c * (e' * (L : ℝ) * (X : ℝ)) := by
        gcongr
        rw [hc]
        linarith
    _ = e * (L : ℝ) * (X : ℝ) := by
        rw [he']
        field_simp

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1
