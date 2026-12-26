import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-299508.R1.H2.R1.H2.R1.H2 (k = 5, h = floor(m^(1/5)) regime):
--   (1) Eliminates the entire high-prime window p > m^(37/100) directly inside this file
--       via elementary 3rd divided differences on g(q) = sqrt(m / q), yielding
--       O(m^(23/120) * log m) = o(m^(1/5));
--   (2) Splits the remaining window 2 * m^(1/5) * sqrt(log m) < p <= m^(37/100) into
--       Pandey (2024) four regimes:
--       H1: 2 * m^(1/5) * sqrt(log m) < p <= m^(21/100) (4th divided difference on m / p^2),
--       H2: m^(21/100) < p <= m^(3/10) / (log m)^130 (Pandey Section 4 elementary differencing),
--       H3: m^(3/10) / (log m)^130 < p <= m^(3/10) * (log m)^15 (critical nilmanifold window),
--       H4: m^(3/10) * (log m)^15 < p <= m^(37/100) (Pandey Section 5.1 approximate parametrization).

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1

open Filter Real Finset
open scoped Topology

/-- Low-prime window for `k = 5`: `2 * m ^ (1/5) * sqrt(log m) < p ≤ m ^ (21/100)`. -/
def H1 : Prop :=
  Tendsto
    (fun m : ℕ =>
      (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ ∧
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
          2 * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) * Real.sqrt (Real.log (m : ℝ)) < (p : ℝ) ∧
          (p : ℝ) ≤ (m : ℝ) ^ ((21 : ℝ) / (100 : ℝ))} : ℝ) /
      (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)))
    atTop (𝓝 0)

/-- Lower-intermediate Pandey elementary differencing window: `m ^ (21/100) < p ≤ m ^ (3/10) / (log m) ^ 130`. -/
def H2 : Prop :=
  Tendsto
    (fun m : ℕ =>
      (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ ∧
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
          (m : ℝ) ^ ((21 : ℝ) / (100 : ℝ)) < (p : ℝ) ∧
          (p : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) / (Real.log (m : ℝ)) ^ (130 : ℕ)} : ℝ) /
      (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)))
    atTop (𝓝 0)

/-- Critical nilmanifold window near `m ^ (3/10)`: `m ^ (3/10) / (log m) ^ 130 < p ≤ m ^ (3/10) * (log m) ^ 15`. -/
def H3 : Prop :=
  Tendsto
    (fun m : ℕ =>
      (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ ∧
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
          (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) / (Real.log (m : ℝ)) ^ (130 : ℕ) < (p : ℝ) ∧
          (p : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) * (Real.log (m : ℝ)) ^ (15 : ℕ)} : ℝ) /
      (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)))
    atTop (𝓝 0)

/-- Upper-intermediate Pandey approximate parametrization window: `m ^ (3/10) * (log m) ^ 15 < p ≤ m ^ (37/100)`. -/
def H4 : Prop :=
  Tendsto
    (fun m : ℕ =>
      (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ ∧
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
          (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) * (Real.log (m : ℝ)) ^ (15 : ℕ) < (p : ℝ) ∧
          (p : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / (100 : ℝ))} : ℝ) /
      (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)))
    atTop (𝓝 0)

lemma hasDerivAt_cubic_prod (a b c t : ℝ) :
    HasDerivAt (fun x => (x - a) * (x - b) * (x - c))
      (3 * t ^ 2 - 2 * (a + b + c) * t + (a * b + b * c + c * a)) t := by
  have h1 : HasDerivAt (fun x => x - a) 1 t := (hasDerivAt_id t).sub_const a
  have h2 : HasDerivAt (fun x => x - b) 1 t := (hasDerivAt_id t).sub_const b
  have h3 : HasDerivAt (fun x => x - c) 1 t := (hasDerivAt_id t).sub_const c
  have h12 := h1.mul h2
  have h123 := h12.mul h3
  exact h123.congr_deriv (by simp only [Pi.mul_apply]; ring)

lemma hasDerivAt_cubic_prod_d1 (a b c t : ℝ) :
    HasDerivAt (fun x => 3 * x ^ 2 - 2 * (a + b + c) * x + (a * b + b * c + c * a))
      (6 * t - 2 * (a + b + c)) t := by
  have h1 : HasDerivAt (fun x => 3 * x ^ 2) (3 * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul 3
  have h2 : HasDerivAt (fun x => 2 * (a + b + c) * x) (2 * (a + b + c) * 1) t :=
    (hasDerivAt_id t).const_mul (2 * (a + b + c))
  have h3 := (h1.sub h2).add_const (a * b + b * c + c * a)
  exact h3.congr_deriv (by ring)

lemma hasDerivAt_cubic_prod_d2 (a b c t : ℝ) :
    HasDerivAt (fun x => 6 * x - 2 * (a + b + c)) 6 t := by
  have h1 : HasDerivAt (fun x => 6 * x) (6 * 1) t := (hasDerivAt_id t).const_mul 6
  exact (h1.sub_const (2 * (a + b + c))).congr_deriv (by ring)

lemma exists_divDiff3_eq {f f' f'' f''' : ℝ → ℝ} {x0 x1 x2 x3 : ℝ}
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3)
    (hf1 : ∀ t ∈ Set.Icc x0 x3, HasDerivAt f (f' t) t)
    (hf2 : ∀ t ∈ Set.Icc x0 x3, HasDerivAt f' (f'' t) t)
    (hf3 : ∀ t ∈ Set.Icc x0 x3, HasDerivAt f'' (f''' t) t) :
    ∃ ξ ∈ Set.Ioo x0 x3,
      f x0 / ((x0 - x1) * (x0 - x2) * (x0 - x3)) +
      f x1 / ((x1 - x0) * (x1 - x2) * (x1 - x3)) +
      f x2 / ((x2 - x0) * (x2 - x1) * (x2 - x3)) +
      f x3 / ((x3 - x0) * (x3 - x1) * (x3 - x2)) = f''' ξ / 6 := by
  set c0 := f x0 / ((x0 - x1) * (x0 - x2) * (x0 - x3))
  set c1 := f x1 / ((x1 - x0) * (x1 - x2) * (x1 - x3))
  set c2 := f x2 / ((x2 - x0) * (x2 - x1) * (x2 - x3))
  set c3 := f x3 / ((x3 - x0) * (x3 - x1) * (x3 - x2))
  let P : ℝ → ℝ := fun t =>
    c0 * ((t - x1) * (t - x2) * (t - x3)) +
    c1 * ((t - x0) * (t - x2) * (t - x3)) +
    c2 * ((t - x0) * (t - x1) * (t - x3)) +
    c3 * ((t - x0) * (t - x1) * (t - x2))
  let P' : ℝ → ℝ := fun t =>
    c0 * (3 * t ^ 2 - 2 * (x1 + x2 + x3) * t + (x1 * x2 + x2 * x3 + x3 * x1)) +
    c1 * (3 * t ^ 2 - 2 * (x0 + x2 + x3) * t + (x0 * x2 + x2 * x3 + x3 * x0)) +
    c2 * (3 * t ^ 2 - 2 * (x0 + x1 + x3) * t + (x0 * x1 + x1 * x3 + x3 * x0)) +
    c3 * (3 * t ^ 2 - 2 * (x0 + x1 + x2) * t + (x0 * x1 + x1 * x2 + x2 * x0))
  let P'' : ℝ → ℝ := fun t =>
    c0 * (6 * t - 2 * (x1 + x2 + x3)) +
    c1 * (6 * t - 2 * (x0 + x2 + x3)) +
    c2 * (6 * t - 2 * (x0 + x1 + x3)) +
    c3 * (6 * t - 2 * (x0 + x1 + x2))
  let H : ℝ → ℝ := fun t => f t - P t
  let H' : ℝ → ℝ := fun t => f' t - P' t
  let H'' : ℝ → ℝ := fun t => f'' t - P'' t
  have hP1 : ∀ t, HasDerivAt P (P' t) t := fun t =>
    (((hasDerivAt_cubic_prod x1 x2 x3 t).const_mul c0).add
      ((hasDerivAt_cubic_prod x0 x2 x3 t).const_mul c1)).add
      ((hasDerivAt_cubic_prod x0 x1 x3 t).const_mul c2) |>.add
      ((hasDerivAt_cubic_prod x0 x1 x2 t).const_mul c3)
  have hP2 : ∀ t, HasDerivAt P' (P'' t) t := fun t =>
    (((hasDerivAt_cubic_prod_d1 x1 x2 x3 t).const_mul c0).add
      ((hasDerivAt_cubic_prod_d1 x0 x2 x3 t).const_mul c1)).add
      ((hasDerivAt_cubic_prod_d1 x0 x1 x3 t).const_mul c2) |>.add
      ((hasDerivAt_cubic_prod_d1 x0 x1 x2 t).const_mul c3)
  have hP3 : ∀ t, HasDerivAt P'' (6 * (c0 + c1 + c2 + c3)) t := by
    intro t
    have h := (((hasDerivAt_cubic_prod_d2 x1 x2 x3 t).const_mul c0).add
      ((hasDerivAt_cubic_prod_d2 x0 x2 x3 t).const_mul c1)).add
      ((hasDerivAt_cubic_prod_d2 x0 x1 x3 t).const_mul c2) |>.add
      ((hasDerivAt_cubic_prod_d2 x0 x1 x2 t).const_mul c3)
    exact h.congr_deriv (by ring)
  have hH1 : ∀ t ∈ Set.Icc x0 x3, HasDerivAt H (H' t) t := fun t ht => (hf1 t ht).sub (hP1 t)
  have hH2 : ∀ t ∈ Set.Icc x0 x3, HasDerivAt H' (H'' t) t := fun t ht => (hf2 t ht).sub (hP2 t)
  have hH3 : ∀ t ∈ Set.Icc x0 x3, HasDerivAt H'' (f''' t - 6 * (c0 + c1 + c2 + c3)) t :=
    fun t ht => (hf3 t ht).sub (hP3 t)
  have hH0 : H x0 = 0 := by
    have hd : (x0 - x1) * (x0 - x2) * (x0 - x3) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> linarith
    dsimp only [H, P, c0]
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    rw [div_mul_cancel₀ _ hd, sub_self]
  have hHx1 : H x1 = 0 := by
    have hd : (x1 - x0) * (x1 - x2) * (x1 - x3) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> linarith
    dsimp only [H, P, c1]
    simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add]
    rw [div_mul_cancel₀ _ hd, sub_self]
  have hHx2 : H x2 = 0 := by
    have hd : (x2 - x0) * (x2 - x1) * (x2 - x3) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> linarith
    dsimp only [H, P, c2]
    simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add]
    rw [div_mul_cancel₀ _ hd, sub_self]
  have hHx3 : H x3 = 0 := by
    have hd : (x3 - x0) * (x3 - x1) * (x3 - x2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> linarith
    dsimp only [H, P, c3]
    simp only [sub_self, mul_zero, add_zero, zero_add]
    rw [div_mul_cancel₀ _ hd, sub_self]
  have hHc : ContinuousOn H (Set.Icc x0 x3) :=
    fun t ht => (hH1 t ht).continuousAt.continuousWithinAt
  have hH'c : ContinuousOn H' (Set.Icc x0 x3) :=
    fun t ht => (hH2 t ht).continuousAt.continuousWithinAt
  have hH''c : ContinuousOn H'' (Set.Icc x0 x3) :=
    fun t ht => (hH3 t ht).continuousAt.continuousWithinAt
  obtain ⟨a1, ha1, ha1_eq⟩ := exists_hasDerivAt_eq_zero h01
    (hHc.mono (Set.Icc_subset_Icc le_rfl (by linarith))) (by linarith)
    (fun t ht => hH1 t ⟨ht.1.le, by linarith [ht.2]⟩)
  obtain ⟨a2, ha2, ha2_eq⟩ := exists_hasDerivAt_eq_zero h12
    (hHc.mono (Set.Icc_subset_Icc (by linarith) (by linarith))) (by linarith)
    (fun t ht => hH1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨a3, ha3, ha3_eq⟩ := exists_hasDerivAt_eq_zero h23
    (hHc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)) (by linarith)
    (fun t ht => hH1 t ⟨by linarith [ht.1], ht.2.le⟩)
  have ha12 : a1 < a2 := lt_trans ha1.2 ha2.1
  have ha23 : a2 < a3 := lt_trans ha2.2 ha3.1
  obtain ⟨b1, hb1, hb1_eq⟩ := exists_hasDerivAt_eq_zero ha12
    (hH'c.mono (Set.Icc_subset_Icc (by linarith [ha1.1]) (by linarith [ha2.2])))
    (by linarith)
    (fun t ht => hH2 t ⟨by linarith [ha1.1, ht.1], by linarith [ha2.2, ht.2]⟩)
  obtain ⟨b2, hb2, hb2_eq⟩ := exists_hasDerivAt_eq_zero ha23
    (hH'c.mono (Set.Icc_subset_Icc (by linarith [ha2.1]) (by linarith [ha3.2])))
    (by linarith)
    (fun t ht => hH2 t ⟨by linarith [ha2.1, ht.1], by linarith [ha3.2, ht.2]⟩)
  have hb12 : b1 < b2 := lt_trans hb1.2 hb2.1
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_zero hb12
    (hH''c.mono (Set.Icc_subset_Icc (by linarith [ha1.1, hb1.1]) (by linarith [ha3.2, hb2.2])))
    (by linarith)
    (fun t ht => hH3 t ⟨by linarith [ha1.1, hb1.1, ht.1], by linarith [ha3.2, hb2.2, ht.2]⟩)
  refine ⟨ξ, ⟨by linarith [ha1.1, hb1.1, hξ.1], by linarith [ha3.2, hb2.2, hξ.2]⟩, ?_⟩
  linarith

lemma divDiff3_inv_sqrt_bounds {m : ℝ} {Q x0 x1 x2 x3 : ℝ}
    (hm : 0 < m) (hQ : 0 < Q)
    (hQ0 : Q ≤ x0) (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h3Q : x3 ≤ 2 * Q) :
    -(5 / 16 : ℝ) * Real.sqrt m * Q ^ (-(7 : ℝ) / 2) ≤
      (Real.sqrt m * x0 ^ (-(1 : ℝ) / 2)) / ((x0 - x1) * (x0 - x2) * (x0 - x3)) +
      (Real.sqrt m * x1 ^ (-(1 : ℝ) / 2)) / ((x1 - x0) * (x1 - x2) * (x1 - x3)) +
      (Real.sqrt m * x2 ^ (-(1 : ℝ) / 2)) / ((x2 - x0) * (x2 - x1) * (x2 - x3)) +
      (Real.sqrt m * x3 ^ (-(1 : ℝ) / 2)) / ((x3 - x0) * (x3 - x1) * (x3 - x2)) ∧
    (Real.sqrt m * x0 ^ (-(1 : ℝ) / 2)) / ((x0 - x1) * (x0 - x2) * (x0 - x3)) +
      (Real.sqrt m * x1 ^ (-(1 : ℝ) / 2)) / ((x1 - x0) * (x1 - x2) * (x1 - x3)) +
      (Real.sqrt m * x2 ^ (-(1 : ℝ) / 2)) / ((x2 - x0) * (x2 - x1) * (x2 - x3)) +
      (Real.sqrt m * x3 ^ (-(1 : ℝ) / 2)) / ((x3 - x0) * (x3 - x1) * (x3 - x2)) ≤
      -(1 / 40 : ℝ) * Real.sqrt m * Q ^ (-(7 : ℝ) / 2) := by
  let g : ℝ → ℝ := fun t => Real.sqrt m * t ^ (-(1 : ℝ) / 2)
  let g' : ℝ → ℝ := fun t => -(1 / 2 : ℝ) * Real.sqrt m * t ^ (-(3 : ℝ) / 2)
  let g'' : ℝ → ℝ := fun t => (3 / 4 : ℝ) * Real.sqrt m * t ^ (-(5 : ℝ) / 2)
  let g''' : ℝ → ℝ := fun t => -(15 / 8 : ℝ) * Real.sqrt m * t ^ (-(7 : ℝ) / 2)
  have ht_pos : ∀ t ∈ Set.Icc x0 x3, 0 < t := fun t ht => lt_of_lt_of_le hQ (hQ0.trans ht.1)
  have hg1 : ∀ t ∈ Set.Icc x0 x3, HasDerivAt g (g' t) t := by
    intro t ht
    have h := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl (ht_pos t ht).ne')).const_mul
      (Real.sqrt m)
    exact h.congr_deriv (by
      dsimp only [g']
      rw [show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by norm_num]
      ring)
  have hg2 : ∀ t ∈ Set.Icc x0 x3, HasDerivAt g' (g'' t) t := by
    intro t ht
    have h := (Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl (ht_pos t ht).ne')).const_mul
      (-(1 / 2 : ℝ) * Real.sqrt m)
    exact h.congr_deriv (by
      dsimp only [g'']
      rw [show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by norm_num]
      ring)
  have hg3 : ∀ t ∈ Set.Icc x0 x3, HasDerivAt g'' (g''' t) t := by
    intro t ht
    have h := (Real.hasDerivAt_rpow_const (p := -(5 : ℝ) / 2) (Or.inl (ht_pos t ht).ne')).const_mul
      ((3 / 4 : ℝ) * Real.sqrt m)
    exact h.congr_deriv (by
      dsimp only [g''']
      rw [show -(5 : ℝ) / 2 - 1 = -(7 : ℝ) / 2 by norm_num]
      ring)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_divDiff3_eq h01 h12 h23 hg1 hg2 hg3
  have hQ_le_ξ : Q ≤ ξ := hQ0.trans hξ.1.le
  have hξ_le_2Q : ξ ≤ 2 * Q := hξ.2.le.trans h3Q
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hQ hQ_le_ξ
  have hpow_le : ξ ^ (-(7 : ℝ) / 2) ≤ Q ^ (-(7 : ℝ) / 2) := by
    rw [show -(7 : ℝ) / 2 = -((7 : ℝ) / 2) by norm_num, Real.rpow_neg hξ_pos.le,
      Real.rpow_neg hQ.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hQ _)
      (Real.rpow_le_rpow hQ.le hQ_le_ξ (by norm_num))
  have hpow_ge : (2 * Q) ^ (-(7 : ℝ) / 2) ≤ ξ ^ (-(7 : ℝ) / 2) := by
    rw [show -(7 : ℝ) / 2 = -((7 : ℝ) / 2) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_neg hξ_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
      (Real.rpow_le_rpow hξ_pos.le hξ_le_2Q (by norm_num))
  have h2pow : (2 : ℝ) ^ ((7 : ℝ) / 2) ≤ 12 := by
    have hsq : ((2 : ℝ) ^ ((7 : ℝ) / 2)) ^ (2 : ℕ) ≤ (12 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((7 : ℝ) / 2)]
  have h2Q_pow : (1 / 12 : ℝ) * Q ^ (-(7 : ℝ) / 2) ≤ (2 * Q) ^ (-(7 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num) hQ.le, show -(7 : ℝ) / 2 = -((7 : ℝ) / 2) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hinv : (1 / 12 : ℝ) ≤ ((2 : ℝ) ^ ((7 : ℝ) / 2))⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) h2pow
    exact mul_le_mul_of_nonneg_right hinv (by positivity)
  have hsqrt_nn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  rw [hξ_eq]
  dsimp only [g''']
  have hval : -(15 / 8 : ℝ) * Real.sqrt m * ξ ^ (-(7 : ℝ) / 2) / 6 =
      -(5 / 16 : ℝ) * Real.sqrt m * ξ ^ (-(7 : ℝ) / 2) := by ring
  rw [hval]
  constructor
  · have := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ (5 / 16 : ℝ) * Real.sqrt m)
    linarith
  · have h1 : (1 / 12 : ℝ) * Q ^ (-(7 : ℝ) / 2) ≤ ξ ^ (-(7 : ℝ) / 2) := h2Q_pow.trans hpow_ge
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (5 / 16 : ℝ) * Real.sqrt m)
    have hpos : 0 ≤ Real.sqrt m * Q ^ (-(7 : ℝ) / 2) := by positivity
    linarith

lemma divDiff3_clear_denom (q0 q1 q2 q3 p0 p1 p2 p3 : ℝ)
    (hd0 : (q0 - q1) * (q0 - q2) * (q0 - q3) ≠ 0)
    (hd1 : (q1 - q0) * (q1 - q2) * (q1 - q3) ≠ 0)
    (hd2 : (q2 - q0) * (q2 - q1) * (q2 - q3) ≠ 0)
    (hd3 : (q3 - q0) * (q3 - q1) * (q3 - q2) ≠ 0) :
    -(p0 * ((q2 - q1) * (q3 - q2) * (q3 - q1))) +
      p1 * ((q2 - q0) * (q3 - q2) * (q3 - q0)) -
      p2 * ((q1 - q0) * (q3 - q1) * (q3 - q0)) +
      p3 * ((q1 - q0) * (q2 - q1) * (q2 - q0)) =
    ((q1 - q0) * (q2 - q1) * (q3 - q2) * (q2 - q0) * (q3 - q1) * (q3 - q0)) *
      (p0 / ((q0 - q1) * (q0 - q2) * (q0 - q3)) +
       p1 / ((q1 - q0) * (q1 - q2) * (q1 - q3)) +
       p2 / ((q2 - q0) * (q2 - q1) * (q2 - q3)) +
       p3 / ((q3 - q0) * (q3 - q1) * (q3 - q2))) := by
  set W := (q1 - q0) * (q2 - q1) * (q3 - q2) * (q2 - q0) * (q3 - q1) * (q3 - q0)
  have hW0 : W = ((q0 - q1) * (q0 - q2) * (q0 - q3)) * (-((q2 - q1) * (q3 - q2) * (q3 - q1))) := by
    dsimp only [W]; ring
  have hW1 : W = ((q1 - q0) * (q1 - q2) * (q1 - q3)) * ((q2 - q0) * (q3 - q2) * (q3 - q0)) := by
    dsimp only [W]; ring
  have hW2 : W = ((q2 - q0) * (q2 - q1) * (q2 - q3)) * (-((q1 - q0) * (q3 - q1) * (q3 - q0))) := by
    dsimp only [W]; ring
  have hW3 : W = ((q3 - q0) * (q3 - q1) * (q3 - q2)) * ((q1 - q0) * (q2 - q1) * (q2 - q0)) := by
    dsimp only [W]; ring
  have ht0 : W * (p0 / ((q0 - q1) * (q0 - q2) * (q0 - q3))) =
      -(p0 * ((q2 - q1) * (q3 - q2) * (q3 - q1))) := by
    rw [hW0, mul_comm ((q0 - q1) * (q0 - q2) * (q0 - q3)), mul_assoc, mul_div_cancel₀ _ hd0]; ring
  have ht1 : W * (p1 / ((q1 - q0) * (q1 - q2) * (q1 - q3))) =
      p1 * ((q2 - q0) * (q3 - q2) * (q3 - q0)) := by
    rw [hW1, mul_comm ((q1 - q0) * (q1 - q2) * (q1 - q3)), mul_assoc, mul_div_cancel₀ _ hd1]; ring
  have ht2 : W * (p2 / ((q2 - q0) * (q2 - q1) * (q2 - q3))) =
      -(p2 * ((q1 - q0) * (q3 - q1) * (q3 - q0))) := by
    rw [hW2, mul_comm ((q2 - q0) * (q2 - q1) * (q2 - q3)), mul_assoc, mul_div_cancel₀ _ hd2]; ring
  have ht3 : W * (p3 / ((q3 - q0) * (q3 - q1) * (q3 - q2))) =
      p3 * ((q1 - q0) * (q2 - q1) * (q2 - q0)) := by
    rw [hW3, mul_comm ((q3 - q0) * (q3 - q1) * (q3 - q2)), mul_assoc, mul_div_cancel₀ _ hd3]; ring
  rw [mul_add, mul_add, mul_add, ht0, ht1, ht2, ht3]
  ring

lemma third_diff_q_gap {m h Q q0 q1 q2 q3 p0 p1 p2 p3 : ℕ}
    (hm : 1 ≤ m) (hQ : 1 ≤ Q)
    (hsmall : 80 * h * Q ^ 3 < m)
    (hQ0 : Q ≤ q0) (h01 : q0 < q1) (h12 : q1 < q2) (h23 : q2 < q3) (h3Q : q3 ≤ 2 * Q)
    (hp0_lo : m ≤ q0 * p0 ^ 2) (hp0_hi : q0 * p0 ^ 2 ≤ m + h)
    (hp1_lo : m ≤ q1 * p1 ^ 2) (hp1_hi : q1 * p1 ^ 2 ≤ m + h)
    (hp2_lo : m ≤ q2 * p2 ^ 2) (hp2_hi : q2 * p2 ^ 2 ≤ m + h)
    (hp3_lo : m ≤ q3 * p3 ^ 2) (hp3_hi : q3 * p3 ^ 2 ≤ m + h) :
    (Q : ℝ) ^ ((7 : ℝ) / 2) ≤ Real.sqrt (m : ℝ) * ((q3 - q0 : ℕ) : ℝ) ^ 6 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrtQ_pos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQ_pos
  have hQ0_r : (Q : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast hQ0
  have h01_r : (q0 : ℝ) < (q1 : ℝ) := by exact_mod_cast h01
  have h12_r : (q1 : ℝ) < (q2 : ℝ) := by exact_mod_cast h12
  have h23_r : (q2 : ℝ) < (q3 : ℝ) := by exact_mod_cast h23
  have h3Q_r : (q3 : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast h3Q
  let g : ℝ → ℝ := fun t => Real.sqrt (m : ℝ) * t ^ (-(1 : ℝ) / 2)
  have happrox : ∀ (q p : ℕ), Q ≤ q → m ≤ q * p ^ 2 → q * p ^ 2 ≤ m + h →
      0 ≤ (p : ℝ) - g (q : ℝ) ∧
      (p : ℝ) - g (q : ℝ) ≤ (h : ℝ) / (2 * Real.sqrt (m : ℝ) * Real.sqrt (Q : ℝ)) := by
    intro q p hQq hlo hhi
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hQ_pos (by exact_mod_cast hQq)
    have hsqrtq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
    have hg_eq : g (q : ℝ) = Real.sqrt (m : ℝ) / Real.sqrt (q : ℝ) := by
      dsimp only [g]
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hq_pos.le,
        ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    have hg_pos : 0 < g (q : ℝ) := by rw [hg_eq]; positivity
    have hg_sq : (g (q : ℝ)) ^ 2 = (m : ℝ) / (q : ℝ) := by
      rw [hg_eq, div_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hq_pos.le]
    have hlo_r : (m : ℝ) / (q : ℝ) ≤ (p : ℝ) ^ 2 := by
      rw [div_le_iff₀ hq_pos]
      have : (m : ℝ) ≤ (q : ℝ) * (p : ℝ) ^ 2 := by exact_mod_cast hlo
      linarith
    have hge : g (q : ℝ) ≤ (p : ℝ) := by
      have : (g (q : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) p]
    have hhi_r : (p : ℝ) ^ 2 - (g (q : ℝ)) ^ 2 ≤ (h : ℝ) / (q : ℝ) := by
      rw [hg_sq, sub_le_iff_le_add, ← add_div, le_div_iff₀ hq_pos]
      have : (q : ℝ) * (p : ℝ) ^ 2 ≤ (m : ℝ) + (h : ℝ) := by exact_mod_cast hhi
      linarith
    have hsum_ge : 2 * g (q : ℝ) ≤ (p : ℝ) + g (q : ℝ) := by linarith
    have hdiff_le : (p : ℝ) - g (q : ℝ) ≤ (h : ℝ) / (2 * Real.sqrt (m : ℝ) * Real.sqrt (q : ℝ)) := by
      have hfac : ((p : ℝ) - g (q : ℝ)) * ((p : ℝ) + g (q : ℝ)) = (p : ℝ) ^ 2 - (g (q : ℝ)) ^ 2 := by
        ring
      have h1 : ((p : ℝ) - g (q : ℝ)) * (2 * g (q : ℝ)) ≤ (h : ℝ) / (q : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_ge (sub_nonneg.mpr hge)
        linarith
      rw [le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right h1 hq_pos.le
      rw [div_mul_cancel₀ _ hq_pos.ne'] at h2
      have hrew : ((p : ℝ) - g (q : ℝ)) * (2 * g (q : ℝ)) * (q : ℝ) =
          ((p : ℝ) - g (q : ℝ)) * (2 * Real.sqrt (m : ℝ) * Real.sqrt (q : ℝ)) := by
        rw [hg_eq]
        have hsqq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
        field_simp [hsqrtq_pos.ne']
        rw [hsqq]
        ring
      linarith
    have hsqrtQ_le : Real.sqrt (Q : ℝ) ≤ Real.sqrt (q : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hQq)
    have hmono : (h : ℝ) / (2 * Real.sqrt (m : ℝ) * Real.sqrt (q : ℝ)) ≤
        (h : ℝ) / (2 * Real.sqrt (m : ℝ) * Real.sqrt (Q : ℝ)) := by
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg h) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hsqrtQ_le (by positivity)
    exact ⟨sub_nonneg.mpr hge, hdiff_le.trans hmono⟩
  set δ := (h : ℝ) / (2 * Real.sqrt (m : ℝ) * Real.sqrt (Q : ℝ))
  have hε0 := happrox q0 p0 hQ0 hp0_lo hp0_hi
  have hε1 := happrox q1 p1 (by omega) hp1_lo hp1_hi
  have hε2 := happrox q2 p2 (by omega) hp2_lo hp2_hi
  have hε3 := happrox q3 p3 (by omega) hp3_lo hp3_hi
  set ε0 := (p0 : ℝ) - g (q0 : ℝ)
  set ε1 := (p1 : ℝ) - g (q1 : ℝ)
  set ε2 := (p2 : ℝ) - g (q2 : ℝ)
  set ε3 := (p3 : ℝ) - g (q3 : ℝ)
  set d0 := ((q0 : ℝ) - (q1 : ℝ)) * ((q0 : ℝ) - (q2 : ℝ)) * ((q0 : ℝ) - (q3 : ℝ))
  set d1 := ((q1 : ℝ) - (q0 : ℝ)) * ((q1 : ℝ) - (q2 : ℝ)) * ((q1 : ℝ) - (q3 : ℝ))
  set d2 := ((q2 : ℝ) - (q0 : ℝ)) * ((q2 : ℝ) - (q1 : ℝ)) * ((q2 : ℝ) - (q3 : ℝ))
  set d3 := ((q3 : ℝ) - (q0 : ℝ)) * ((q3 : ℝ) - (q1 : ℝ)) * ((q3 : ℝ) - (q2 : ℝ))
  have habs_ge1 : ∀ a b : ℕ, a < b → (1 : ℝ) ≤ |(b : ℝ) - (a : ℝ)| ∧ (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
    intro a b hab
    have h1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    rw [abs_of_pos (by linarith), abs_sub_comm, abs_of_pos (by linarith)]
    exact ⟨h1, h1⟩
  have hd0_ge : (1 : ℝ) ≤ |d0| := by
    dsimp only [d0]
    rw [abs_mul, abs_mul]
    have h1 := (habs_ge1 q0 q1 h01).2
    have h2 := (habs_ge1 q0 q2 (by omega)).2
    have h3 := (habs_ge1 q0 q3 (by omega)).2
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hd1_ge : (1 : ℝ) ≤ |d1| := by
    dsimp only [d1]
    rw [abs_mul, abs_mul]
    have h1 := (habs_ge1 q0 q1 h01).1
    have h2 := (habs_ge1 q1 q2 h12).2
    have h3 := (habs_ge1 q1 q3 (by omega)).2
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hd2_ge : (1 : ℝ) ≤ |d2| := by
    dsimp only [d2]
    rw [abs_mul, abs_mul]
    have h1 := (habs_ge1 q0 q2 (by omega)).1
    have h2 := (habs_ge1 q1 q2 h12).1
    have h3 := (habs_ge1 q2 q3 h23).2
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hd3_ge : (1 : ℝ) ≤ |d3| := by
    dsimp only [d3]
    rw [abs_mul, abs_mul]
    have h1 := (habs_ge1 q0 q3 (by omega)).1
    have h2 := (habs_ge1 q1 q3 (by omega)).1
    have h3 := (habs_ge1 q2 q3 h23).1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  set Pdd := (p0 : ℝ) / d0 + (p1 : ℝ) / d1 + (p2 : ℝ) / d2 + (p3 : ℝ) / d3
  set Gdd := g (q0 : ℝ) / d0 + g (q1 : ℝ) / d1 + g (q2 : ℝ) / d2 + g (q3 : ℝ) / d3
  set Edd := ε0 / d0 + ε1 / d1 + ε2 / d2 + ε3 / d3
  have hsplit : Pdd = Gdd + Edd := by
    dsimp only [Pdd, Gdd, Edd, ε0, ε1, ε2, ε3, d0, d1, d2, d3]
    ring
  have hEdd_le : |Edd| ≤ 4 * δ := by
    have hterm : ∀ ε d : ℝ, 0 ≤ ε → ε ≤ δ → (1 : ℝ) ≤ |d| → |ε / d| ≤ δ := by
      intro ε d hε0' hεd hd1
      rw [abs_div, abs_of_nonneg hε0']
      exact (div_le_self hε0' hd1).trans hεd
    have t0 := hterm ε0 d0 hε0.1 hε0.2 hd0_ge
    have t1 := hterm ε1 d1 hε1.1 hε1.2 hd1_ge
    have t2 := hterm ε2 d2 hε2.1 hε2.2 hd2_ge
    have t3 := hterm ε3 d3 hε3.1 hε3.2 hd3_ge
    have htri := abs_add_le (ε0 / d0 + ε1 / d1 + ε2 / d2) (ε3 / d3)
    have htri2 := abs_add_le (ε0 / d0 + ε1 / d1) (ε2 / d2)
    have htri3 := abs_add_le (ε0 / d0) (ε1 / d1)
    linarith
  have hG := divDiff3_inv_sqrt_bounds hm_pos hQ_pos hQ0_r h01_r h12_r h23_r h3Q_r
  have h4δ_lt : 4 * δ < (1 / 40 : ℝ) * Real.sqrt (m : ℝ) * (Q : ℝ) ^ (-(7 : ℝ) / 2) := by
    dsimp only [δ]
    have hsmall_r : 80 * (h : ℝ) * (Q : ℝ) ^ (3 : ℕ) < (m : ℝ) := by exact_mod_cast hsmall
    have hQpow : (Q : ℝ) ^ (-(7 : ℝ) / 2) = ((Q : ℝ) ^ (3 : ℕ) * Real.sqrt (Q : ℝ))⁻¹ := by
      rw [show -(7 : ℝ) / 2 = -((7 : ℝ) / 2) by norm_num, Real.rpow_neg hQ_pos.le]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hQ_pos]
      norm_num
    rw [hQpow]
    have hden_pos : 0 < (Q : ℝ) ^ (3 : ℕ) * Real.sqrt (Q : ℝ) := by positivity
    have hlhs : 4 * ((h : ℝ) / (2 * Real.sqrt (m : ℝ) * Real.sqrt (Q : ℝ))) =
        2 * (h : ℝ) / (Real.sqrt (m : ℝ) * Real.sqrt (Q : ℝ)) := by
      field_simp [hsqrtm_pos.ne', hsqrtQ_pos.ne']
      ring
    rw [hlhs, show (1 / 40 : ℝ) * Real.sqrt (m : ℝ) * ((Q : ℝ) ^ (3 : ℕ) * Real.sqrt (Q : ℝ))⁻¹ =
        Real.sqrt (m : ℝ) / (40 * (Q : ℝ) ^ (3 : ℕ) * Real.sqrt (Q : ℝ)) by ring]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsqm : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    have h1 : 2 * (h : ℝ) * (40 * (Q : ℝ) ^ (3 : ℕ) * Real.sqrt (Q : ℝ)) =
        80 * (h : ℝ) * (Q : ℝ) ^ (3 : ℕ) * Real.sqrt (Q : ℝ) := by ring
    have h2 : Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (Q : ℝ)) =
        (m : ℝ) * Real.sqrt (Q : ℝ) := by rw [← mul_assoc, hsqm]
    rw [h1, h2]
    exact mul_lt_mul_of_pos_right hsmall_r hsqrtQ_pos
  have hG1 : -(5 / 16 : ℝ) * Real.sqrt (m : ℝ) * (Q : ℝ) ^ (-(7 : ℝ) / 2) ≤ Gdd := hG.1
  have hG2 : Gdd ≤ -(1 / 40 : ℝ) * Real.sqrt (m : ℝ) * (Q : ℝ) ^ (-(7 : ℝ) / 2) := hG.2
  have hPdd_neg : Pdd < 0 := by
    have hE_le : Edd ≤ 4 * δ := (le_abs_self Edd).trans hEdd_le
    linarith
  have hPdd_lo : -(Real.sqrt (m : ℝ) * (Q : ℝ) ^ (-(7 : ℝ) / 2)) ≤ Pdd := by
    have hE_ge : -(4 * δ) ≤ Edd := by linarith [neg_abs_le Edd]
    have hpos : 0 ≤ Real.sqrt (m : ℝ) * (Q : ℝ) ^ (-(7 : ℝ) / 2) := by positivity
    linarith
  set a01 : ℤ := (q1 : ℤ) - (q0 : ℤ)
  set a12 : ℤ := (q2 : ℤ) - (q1 : ℤ)
  set a23 : ℤ := (q3 : ℤ) - (q2 : ℤ)
  set a02 : ℤ := (q2 : ℤ) - (q0 : ℤ)
  set a13 : ℤ := (q3 : ℤ) - (q1 : ℤ)
  set a03 : ℤ := (q3 : ℤ) - (q0 : ℤ)
  set W : ℤ := a01 * a12 * a23 * a02 * a13 * a03
  set D : ℤ := -(p0 : ℤ) * (a12 * a23 * a13) + (p1 : ℤ) * (a02 * a23 * a03) -
      (p2 : ℤ) * (a01 * a13 * a03) + (p3 : ℤ) * (a01 * a12 * a02)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by
    have : 0 < W := by
      have ha01 : 0 < a01 := by omega
      have ha12 : 0 < a12 := by omega
      have ha23 : 0 < a23 := by omega
      have ha02 : 0 < a02 := by omega
      have ha13 : 0 < a13 := by omega
      have ha03 : 0 < a03 := by omega
      positivity
    exact_mod_cast this
  have hD_eq : (D : ℝ) = (W : ℝ) * Pdd := by
    have hd0_ne : d0 ≠ 0 := fun h => by rw [h, abs_zero] at hd0_ge; linarith
    have hd1_ne : d1 ≠ 0 := fun h => by rw [h, abs_zero] at hd1_ge; linarith
    have hd2_ne : d2 ≠ 0 := fun h => by rw [h, abs_zero] at hd2_ge; linarith
    have hd3_ne : d3 ≠ 0 := fun h => by rw [h, abs_zero] at hd3_ge; linarith
    have hcl := divDiff3_clear_denom (q0 : ℝ) (q1 : ℝ) (q2 : ℝ) (q3 : ℝ)
      (p0 : ℝ) (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) hd0_ne hd1_ne hd2_ne hd3_ne
    have hDc : (D : ℝ) =
        -((p0 : ℝ) * (((q2 : ℝ) - (q1 : ℝ)) * ((q3 : ℝ) - (q2 : ℝ)) * ((q3 : ℝ) - (q1 : ℝ)))) +
        (p1 : ℝ) * (((q2 : ℝ) - (q0 : ℝ)) * ((q3 : ℝ) - (q2 : ℝ)) * ((q3 : ℝ) - (q0 : ℝ))) -
        (p2 : ℝ) * (((q1 : ℝ) - (q0 : ℝ)) * ((q3 : ℝ) - (q1 : ℝ)) * ((q3 : ℝ) - (q0 : ℝ))) +
        (p3 : ℝ) * (((q1 : ℝ) - (q0 : ℝ)) * ((q2 : ℝ) - (q1 : ℝ)) * ((q2 : ℝ) - (q0 : ℝ))) := by
      simp only [D, a01, a12, a23, a02, a13, a03, Int.cast_add, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, Int.cast_natCast]
      ring
    have hWc : (W : ℝ) =
        ((q1 : ℝ) - (q0 : ℝ)) * ((q2 : ℝ) - (q1 : ℝ)) * ((q3 : ℝ) - (q2 : ℝ)) *
        ((q2 : ℝ) - (q0 : ℝ)) * ((q3 : ℝ) - (q1 : ℝ)) * ((q3 : ℝ) - (q0 : ℝ)) := by
      simp only [W, a01, a12, a23, a02, a13, a03, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [hDc, hcl, ← hWc]
  have hD_neg : (D : ℝ) < 0 := by rw [hD_eq]; exact mul_neg_of_pos_of_neg hW_pos hPdd_neg
  have hD_le_neg1 : (1 : ℝ) ≤ -(D : ℝ) := by
    have hDz : D < 0 := by exact_mod_cast hD_neg
    have hDz1 : 1 ≤ -D := by omega
    exact_mod_cast hDz1
  have hW_le : (W : ℝ) ≤ ((q3 - q0 : ℕ) : ℝ) ^ 6 := by
    have hW_z : W ≤ ((q3 - q0 : ℕ) : ℤ) ^ 6 := by
      set Lz : ℤ := ((q3 - q0 : ℕ) : ℤ)
      have h1 : a01 ≤ Lz := by omega
      have h2 : a12 ≤ Lz := by omega
      have h3 : a23 ≤ Lz := by omega
      have h4 : a02 ≤ Lz := by omega
      have h5 : a13 ≤ Lz := by omega
      have h6 : a03 ≤ Lz := by omega
      have n1 : 0 ≤ a01 := by omega
      have n2 : 0 ≤ a12 := by omega
      have n3 : 0 ≤ a23 := by omega
      have n4 : 0 ≤ a02 := by omega
      have n5 : 0 ≤ a13 := by omega
      have n6 : 0 ≤ a03 := by omega
      have nL : 0 ≤ Lz := by omega
      have p12 : a01 * a12 ≤ Lz * Lz := mul_le_mul h1 h2 n2 nL
      have p34 : a23 * a02 ≤ Lz * Lz := mul_le_mul h3 h4 n4 nL
      have p56 : a13 * a03 ≤ Lz * Lz := mul_le_mul h5 h6 n6 nL
      have p14 : (a01 * a12) * (a23 * a02) ≤ (Lz * Lz) * (Lz * Lz) :=
        mul_le_mul p12 p34 (mul_nonneg n3 n4) (mul_nonneg nL nL)
      have p16 : ((a01 * a12) * (a23 * a02)) * (a13 * a03) ≤
          ((Lz * Lz) * (Lz * Lz)) * (Lz * Lz) :=
        mul_le_mul p14 p56 (mul_nonneg n5 n6) (mul_nonneg (mul_nonneg nL nL) (mul_nonneg nL nL))
      have hW_rw : W = ((a01 * a12) * (a23 * a02)) * (a13 * a03) := by dsimp only [W]; ring
      have hL_rw : Lz ^ 6 = ((Lz * Lz) * (Lz * Lz)) * (Lz * Lz) := by ring
      rw [hW_rw, hL_rw]
      exact p16
    exact_mod_cast hW_z
  have h1_le : (1 : ℝ) ≤ ((q3 - q0 : ℕ) : ℝ) ^ 6 * (Real.sqrt (m : ℝ) * (Q : ℝ) ^ (-(7 : ℝ) / 2)) := by
    have hneg : -(D : ℝ) = (W : ℝ) * (-Pdd) := by rw [hD_eq]; ring
    have hle1 : (W : ℝ) * (-Pdd) ≤ (W : ℝ) * (Real.sqrt (m : ℝ) * (Q : ℝ) ^ (-(7 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hW_pos.le
    have hle2 : (W : ℝ) * (Real.sqrt (m : ℝ) * (Q : ℝ) ^ (-(7 : ℝ) / 2)) ≤
        ((q3 - q0 : ℕ) : ℝ) ^ 6 * (Real.sqrt (m : ℝ) * (Q : ℝ) ^ (-(7 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_right hW_le (by positivity)
    linarith
  have hmulQ := mul_le_mul_of_nonneg_right h1_le
    (Real.rpow_nonneg hQ_pos.le ((7 : ℝ) / 2))
  have hcancel : (Q : ℝ) ^ (-(7 : ℝ) / 2) * (Q : ℝ) ^ ((7 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hQ_pos]
    norm_num
  have hrhs : ((q3 - q0 : ℕ) : ℝ) ^ 6 * (Real.sqrt (m : ℝ) * (Q : ℝ) ^ (-(7 : ℝ) / 2)) *
      (Q : ℝ) ^ ((7 : ℝ) / 2) = Real.sqrt (m : ℝ) * ((q3 - q0 : ℕ) : ℝ) ^ 6 := by
    calc
      ((q3 - q0 : ℕ) : ℝ) ^ 6 * (Real.sqrt (m : ℝ) * (Q : ℝ) ^ (-(7 : ℝ) / 2)) *
          (Q : ℝ) ^ ((7 : ℝ) / 2)
          = Real.sqrt (m : ℝ) * ((q3 - q0 : ℕ) : ℝ) ^ 6 *
              ((Q : ℝ) ^ (-(7 : ℝ) / 2) * (Q : ℝ) ^ ((7 : ℝ) / 2)) := by ring
      _ = Real.sqrt (m : ℝ) * ((q3 - q0 : ℕ) : ℝ) ^ 6 := by rw [hcancel, mul_one]
  linarith

lemma dyadic_q_card_le {m h Q : ℕ} (A : Finset ℕ)
    (hm : 1 ≤ m) (hQ : 1 ≤ Q) (hsmall : 80 * h * Q ^ 3 < m)
    (hA : ∀ q ∈ A, Q ≤ q ∧ q ≤ 2 * Q ∧ ∃ p : ℕ, m ≤ q * p ^ 2 ∧ q * p ^ 2 ≤ m + h) :
    (A.card : ℝ) ≤ 3 + 3 * (Q : ℝ) ^ ((5 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 12) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  by_cases hcard0 : A.card = 0
  · rw [hcard0, Nat.cast_zero]
    positivity
  · set N := A.card
    have hN_pos : 0 < N := Nat.pos_of_ne_zero hcard0
    let e : Fin N ↪o ℕ := A.orderEmbOfFin rfl
    set Δ : ℝ := ((Q : ℝ) ^ ((7 : ℝ) / 2) / Real.sqrt (m : ℝ)) ^ ((1 : ℝ) / 6)
    have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos (by positivity) _
    have hstep_gap : ∀ i : ℕ, (hi : i + 3 < N) →
        Δ ≤ (e ⟨i + 3, hi⟩ : ℝ) - (e ⟨i, by omega⟩ : ℝ) := by
      intro i hi
      set q0 := e ⟨i, by omega⟩
      set q1 := e ⟨i + 1, by omega⟩
      set q2 := e ⟨i + 2, by omega⟩
      set q3 := e ⟨i + 3, hi⟩
      have h01 : q0 < q1 := e.strictMono (by simp [Fin.lt_def])
      have h12 : q1 < q2 := e.strictMono (by simp [Fin.lt_def])
      have h23 : q2 < q3 := e.strictMono (by simp [Fin.lt_def])
      rcases hA q0 (A.orderEmbOfFin_mem rfl ⟨i, by omega⟩) with ⟨hQ0, _, p0, hp0a, hp0b⟩
      rcases hA q1 (A.orderEmbOfFin_mem rfl ⟨i + 1, by omega⟩) with ⟨_, _, p1, hp1a, hp1b⟩
      rcases hA q2 (A.orderEmbOfFin_mem rfl ⟨i + 2, by omega⟩) with ⟨_, _, p2, hp2a, hp2b⟩
      rcases hA q3 (A.orderEmbOfFin_mem rfl ⟨i + 3, hi⟩) with ⟨_, h3Q, p3, hp3a, hp3b⟩
      have hgap := third_diff_q_gap hm hQ hsmall hQ0 h01 h12 h23 h3Q
        hp0a hp0b hp1a hp1b hp2a hp2b hp3a hp3b
      have hdiv : (Q : ℝ) ^ ((7 : ℝ) / 2) / Real.sqrt (m : ℝ) ≤ ((q3 - q0 : ℕ) : ℝ) ^ 6 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 6)
      have hrhs : (((q3 - q0 : ℕ) : ℝ) ^ 6) ^ ((1 : ℝ) / 6) = ((q3 - q0 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      rw [hrhs] at hpow
      have hsub : ((q3 - q0 : ℕ) : ℝ) = (q3 : ℝ) - (q0 : ℝ) :=
        Nat.cast_sub (by omega : q0 ≤ q3)
      linarith
    have hind : ∀ r : ℕ, (hr : 3 * r < N) →
        (e ⟨0, hN_pos⟩ : ℝ) + (r : ℝ) * Δ ≤ (e ⟨3 * r, hr⟩ : ℝ) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hst := hstep_gap (3 * r) (by omega)
        have hidx : (⟨3 * r + 3, by omega⟩ : Fin N) = ⟨3 * (r + 1), hr⟩ := by
          ext; simp; ring
        rw [hidx] at hst
        push_cast
        linarith
    set t := (N - 1) / 3
    have ht_lt : 3 * t < N := by
      have hmul : 3 * t ≤ N - 1 := Nat.mul_div_le (N - 1) 3
      omega
    have htele := hind t ht_lt
    have he0_ge : (Q : ℝ) ≤ (e ⟨0, hN_pos⟩ : ℝ) := by
      exact_mod_cast (hA _ (A.orderEmbOfFin_mem rfl ⟨0, hN_pos⟩)).1
    have het_le : (e ⟨3 * t, ht_lt⟩ : ℝ) ≤ 2 * (Q : ℝ) := by
      exact_mod_cast (hA _ (A.orderEmbOfFin_mem rfl ⟨3 * t, ht_lt⟩)).2.1
    have htΔ_le : (t : ℝ) * Δ ≤ (Q : ℝ) := by linarith
    have ht_le : (t : ℝ) ≤ (Q : ℝ) ^ ((5 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 12) := by
      have h1 : (t : ℝ) ≤ (Q : ℝ) / Δ := (le_div_iff₀ hΔ_pos).mpr htΔ_le
      have hrew : (Q : ℝ) / Δ = (Q : ℝ) ^ ((5 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 12) := by
        dsimp only [Δ]
        rw [Real.div_rpow (by positivity) (by positivity), div_div_eq_mul_div,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hQ_pos.le]
        have h12 : (1 : ℝ) / 2 * ((1 : ℝ) / 6) = (1 : ℝ) / 12 := by norm_num
        have h712 : (7 : ℝ) / 2 * ((1 : ℝ) / 6) = (7 : ℝ) / 12 := by norm_num
        rw [h12, h712, div_eq_iff (Real.rpow_pos_of_pos hQ_pos _).ne']
        calc
          (Q : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 12)
              = (Q : ℝ) ^ ((5 : ℝ) / 12 + (7 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 12) := by
                norm_num
          _ = (Q : ℝ) ^ ((5 : ℝ) / 12) * (Q : ℝ) ^ ((7 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 12) := by
                rw [Real.rpow_add hQ_pos]
          _ = (Q : ℝ) ^ ((5 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 12) * (Q : ℝ) ^ ((7 : ℝ) / 12) := by
                ring
      linarith
    have hN_le : N ≤ 3 + 3 * t := by
      have hdiv : N - 1 < 3 * (t + 1) := Nat.lt_mul_div_succ (N - 1) (by norm_num)
      omega
    have hN_r : (N : ℝ) ≤ 3 + 3 * (t : ℝ) := by exact_mod_cast hN_le
    linarith

lemma high_prime_tendsto_zero :
    Tendsto
      (fun m : ℕ =>
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
            (m : ℝ) ^ ((37 : ℝ) / (100 : ℝ)) < (p : ℝ)} : ℝ) /
        (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)))
      atTop (𝓝 0) := by
  have hlog_lim : Tendsto
      (fun m : ℕ => 36 * (Real.log (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (120 : ℝ))))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (120 : ℝ)))
        atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 120)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    simpa using hbase.const_mul 36
  have hev_small : ∀ᶠ m : ℕ in atTop, (640 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / 50) := by
    have htop : Tendsto (fun m : ℕ => (m : ℝ) ^ ((1 : ℝ) / 50)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 50)).comp tendsto_natCast_atTop_atTop
    exact htop.eventually_gt_atTop 640
  have hev_sep : ∀ᶠ m : ℕ in atTop, 2 * (m : ℝ) ^ ((1 : ℝ) / 5) < Real.sqrt (m : ℝ) := by
    have htop : Tendsto (fun m : ℕ => (m : ℝ) ^ ((3 : ℝ) / 10)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 10)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htop.eventually_gt_atTop 2, eventually_ge_atTop (1 : ℕ)] with m hm2 hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [Real.sqrt_eq_rpow]
    have hmul : (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((3 : ℝ) / 10) = (m : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hm_pos]
      norm_num
    have := mul_lt_mul_of_pos_left hm2 (Real.rpow_pos_of_pos hm_pos ((1 : ℝ) / 5))
    linarith
  refine squeeze_zero' ?_ ?_ hlog_lim
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    positivity
  · filter_upwards [eventually_ge_atTop (32 : ℕ), hev_small, hev_sep] with m hm hm640 hmsep
    classical
    set M : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
    set L : ℝ := Real.log (m : ℝ)
    set h : ℕ := ⌊M⌋₊
    set S := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ (m : ℝ) ^ ((37 : ℝ) / (100 : ℝ)) < (p : ℝ)}
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hM_pos : 0 < M := Real.rpow_pos_of_pos hm_pos _
    have hh_le_M : (h : ℝ) ≤ M := Nat.floor_le hM_pos.le
    have hM_le_m : M ≤ (m : ℝ) := by
      calc
        (m : ℝ) ^ ((1 : ℝ) / 5) ≤ (m : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
        _ = (m : ℝ) := Real.rpow_one _
    have hL_gt1 : 1 < L := by
      have he : Real.exp 1 < (m : ℝ) := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
        linarith
      have hlog := Real.log_lt_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at hlog
    set Qmax : ℝ := 2 * (m : ℝ) ^ ((26 : ℝ) / 100)
    set A : Finset ℕ :=
      (Finset.Icc 1 (2 * m)).filter fun q =>
        (q : ℝ) ≤ Qmax ∧ ∃ p : ℕ, m ≤ q * p ^ 2 ∧ q * p ^ 2 ≤ m + h
    have hS_le_A : S.ncard ≤ A.card := by
      let f : ℕ → ℕ := fun n =>
        if hn : n ∈ S then n / (Classical.choose hn.2.2) ^ 2 else 0
      have hmaps : Set.MapsTo f S (A : Set ℕ) := by
        intro n hn
        have hf : f n = n / (Classical.choose hn.2.2) ^ 2 := dif_pos hn
        set p := Classical.choose hn.2.2
        have hspec := Classical.choose_spec hn.2.2
        set q := n / p ^ 2
        rw [hf]
        show q ∈ A
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hmul_eq : q * p ^ 2 = n := by
          rw [mul_comm]
          exact Nat.mul_div_cancel' hspec.2.1
        have hq_pos : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, zero_mul] at hmul_eq
          have : m ≤ n := hn.1
          omega
        have hp2_gt : (m : ℝ) ^ ((74 : ℝ) / 100) < (p : ℝ) ^ 2 := by
          have h1 : ((m : ℝ) ^ ((37 : ℝ) / 100)) ^ 2 < (p : ℝ) ^ 2 :=
            pow_lt_pow_left₀ hspec.2.2 (by positivity) (by norm_num)
          have h2 : ((m : ℝ) ^ ((37 : ℝ) / 100)) ^ 2 = (m : ℝ) ^ ((74 : ℝ) / 100) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
            norm_num
          linarith
        have hn_le_2m : (n : ℝ) ≤ 2 * (m : ℝ) := by
          have : (n : ℝ) ≤ (m : ℝ) + (h : ℝ) := by exact_mod_cast hn.2.1
          linarith
        have hq_le_Qmax : (q : ℝ) ≤ Qmax := by
          have hmul_r : (q : ℝ) * (p : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast hmul_eq
          have h1 : (q : ℝ) * (m : ℝ) ^ ((74 : ℝ) / 100) ≤ (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left hp2_gt.le (Nat.cast_nonneg q)
            linarith
          have h2 : (q : ℝ) * (m : ℝ) ^ ((74 : ℝ) / 100) ≤ 2 * (m : ℝ) := h1.trans hn_le_2m
          have hmul_pow : (m : ℝ) ^ ((26 : ℝ) / 100) * (m : ℝ) ^ ((74 : ℝ) / 100) = (m : ℝ) := by
            rw [← Real.rpow_add hm_pos]
            norm_num
          have h3 : (q : ℝ) * (m : ℝ) ^ ((74 : ℝ) / 100) ≤
              Qmax * (m : ℝ) ^ ((74 : ℝ) / 100) := by
            dsimp only [Qmax]
            calc
              (q : ℝ) * (m : ℝ) ^ ((74 : ℝ) / 100) ≤ 2 * (m : ℝ) := h2
              _ = 2 * ((m : ℝ) ^ ((26 : ℝ) / 100) * (m : ℝ) ^ ((74 : ℝ) / 100)) := by rw [hmul_pow]
              _ = 2 * (m : ℝ) ^ ((26 : ℝ) / 100) * (m : ℝ) ^ ((74 : ℝ) / 100) := by ring
          exact le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hm_pos _)
        have hq_le_2m : q ≤ 2 * m := by
          have h1 : (m : ℝ) ^ ((26 : ℝ) / 100) ≤ (m : ℝ) := by
            calc
              (m : ℝ) ^ ((26 : ℝ) / 100) ≤ (m : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
              _ = (m : ℝ) := Real.rpow_one _
          have : (q : ℝ) ≤ 2 * (m : ℝ) := by dsimp only [Qmax] at hq_le_Qmax; linarith
          exact_mod_cast this
        exact ⟨⟨hq_pos, hq_le_2m⟩, hq_le_Qmax, p, hmul_eq ▸ hn.1, hmul_eq ▸ hn.2.1⟩
      have hinj : Set.InjOn f S := by
        intro n1 hn1 n2 hn2 heq
        have hf1 : f n1 = n1 / (Classical.choose hn1.2.2) ^ 2 := dif_pos hn1
        have hf2 : f n2 = n2 / (Classical.choose hn2.2.2) ^ 2 := dif_pos hn2
        set p1 := Classical.choose hn1.2.2
        set p2 := Classical.choose hn2.2.2
        have hs1 := Classical.choose_spec hn1.2.2
        have hs2 := Classical.choose_spec hn2.2.2
        set q := n1 / p1 ^ 2
        have hq2 : n2 / p2 ^ 2 = q := by rw [← hf2, ← heq, hf1]
        have hn1_eq : q * p1 ^ 2 = n1 := by rw [mul_comm]; exact Nat.mul_div_cancel' hs1.2.1
        have hn2_eq : q * p2 ^ 2 = n2 := by
          rw [← hq2, mul_comm]; exact Nat.mul_div_cancel' hs2.2.1
        have hcontra : ∀ a b : ℕ, a < b → m ≤ q * a ^ 2 → q * b ^ 2 ≤ m + h → False := by
          intro a b hab hlo hhi
          have hq_pos : 1 ≤ q := by
            by_contra h0; have hq0 : q = 0 := by omega
            rw [hq0, zero_mul] at hlo; omega
          have ha_pos : 1 ≤ a := by
            by_contra h0; have ha0 : a = 0 := by omega
            rw [ha0] at hlo; simp at hlo; omega
          have hdiff : q * (2 * a + 1) ≤ h := by
            have hb_ge : a + 1 ≤ b := hab
            have hsq : (a + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hb_ge 2
            have h1 : q * (a + 1) ^ 2 ≤ q * b ^ 2 := Nat.mul_le_mul_left q hsq
            have h2 : q * (a + 1) ^ 2 = q * a ^ 2 + q * (2 * a + 1) := by ring
            omega
          have ha_le : (a : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := by
            have ha2 : (a : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by
              have h1 : a ^ 2 ≤ q * a ^ 2 := Nat.le_mul_of_pos_left _ hq_pos
              have h2 : q * a ^ 2 ≤ m + h := by
                have : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab.le 2
                have : q * a ^ 2 ≤ q * b ^ 2 := Nat.mul_le_mul_left q this
                omega
              have h3 : (a : ℝ) ^ 2 ≤ (m : ℝ) + (h : ℝ) := by exact_mod_cast h1.trans h2
              linarith
            have := Real.sqrt_le_sqrt ha2
            rwa [Real.sqrt_sq (Nat.cast_nonneg a)] at this
          have hqa_ge : (m : ℝ) ≤ (q : ℝ) * (a : ℝ) * (a : ℝ) := by
            have : (m : ℝ) ≤ (q : ℝ) * (a : ℝ) ^ 2 := by exact_mod_cast hlo
            linarith [show (q : ℝ) * (a : ℝ) ^ 2 = (q : ℝ) * (a : ℝ) * (a : ℝ) by ring]
          have hqa_le : 2 * ((q : ℝ) * (a : ℝ)) ≤ (h : ℝ) := by
            have : (q : ℝ) * (2 * (a : ℝ) + 1) ≤ (h : ℝ) := by exact_mod_cast hdiff
            have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
            linarith
          have hprod : 2 * (m : ℝ) ≤ (h : ℝ) * Real.sqrt (2 * (m : ℝ)) := by
            have h1 := mul_le_mul hqa_le ha_le (Nat.cast_nonneg a) (Nat.cast_nonneg h)
            linarith
          have hsqrt2 : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
            Real.sqrt_mul (by norm_num) (m : ℝ)
          rw [hsqrt2] at hprod
          have hsq2_lt : Real.sqrt 2 < 2 := by
            have : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
            have h4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            linarith
          have hlt1 : (h : ℝ) * (Real.sqrt 2 * Real.sqrt (m : ℝ)) <
              (2 * M) * Real.sqrt (m : ℝ) := by
            have h1 : (h : ℝ) * Real.sqrt 2 < M * 2 := by
              have hle : (h : ℝ) * Real.sqrt 2 ≤ M * Real.sqrt 2 :=
                mul_le_mul_of_nonneg_right hh_le_M (Real.sqrt_nonneg 2)
              have hlt : M * Real.sqrt 2 < M * 2 := mul_lt_mul_of_pos_left hsq2_lt hM_pos
              linarith
            have h2 := mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hm_pos)
            linarith
          have hlt2 : 2 * M * Real.sqrt (m : ℝ) < Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
            mul_lt_mul_of_pos_right hmsep (Real.sqrt_pos.mpr hm_pos)
          have hsqm : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
            Real.mul_self_sqrt hm_pos.le
          linarith
        rcases lt_trichotomy p1 p2 with hlt | heqp | hgt
        · exact False.elim (hcontra p1 p2 hlt (hn1_eq ▸ hn1.1) (hn2_eq ▸ hn2.2.1))
        · rw [← hn1_eq, ← hn2_eq, heqp]
        · exact False.elim (hcontra p2 p1 hgt (hn2_eq ▸ hn2.1) (hn1_eq ▸ hn1.2.1))
      have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet A)
      rwa [Set.ncard_coe_finset] at hle
    set J : ℕ := Nat.log 2 (2 * m) + 1
    let blk : ℕ → Finset ℕ := fun j =>
      A.filter fun q => 2 ^ j ≤ q ∧ q ≤ 2 * 2 ^ j
    have hA_sub : A ⊆ (Finset.range J).biUnion blk := by
      intro q hq
      rw [Finset.mem_biUnion]
      have hq_Icc := (Finset.mem_filter.mp hq).1
      have hq_pos : 1 ≤ q := (Finset.mem_Icc.mp hq_Icc).1
      have hq_hi : q ≤ 2 * m := (Finset.mem_Icc.mp hq_Icc).2
      set j := Nat.log 2 q
      have hj_lo : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hj_hi : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
      have hj_lt : j < J := by
        have hmono : Nat.log 2 q ≤ Nat.log 2 (2 * m) := Nat.log_mono_right hq_hi
        omega
      refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
      rw [Finset.mem_filter]
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      exact ⟨hq, hj_lo, by omega⟩
    have hA_card_le : A.card ≤ ∑ j ∈ Finset.range J, (blk j).card :=
      (Finset.card_le_card hA_sub).trans Finset.card_biUnion_le
    have hblk_bound : ∀ j ∈ Finset.range J,
        ((blk j).card : ℝ) ≤ 9 * (m : ℝ) ^ ((23 : ℝ) / 120) := by
      intro j _
      by_cases hne : (blk j).Nonempty
      · set Qj : ℕ := 2 ^ j
        have hQj_pos : 1 ≤ Qj := Nat.one_le_pow j 2 (by norm_num)
        have hQj_le_Qmax : (Qj : ℝ) ≤ Qmax := by
          rcases hne with ⟨q0, hq0⟩
          have h1 := Finset.mem_filter.mp hq0
          have h2 := Finset.mem_filter.mp h1.1
          exact le_trans (by exact_mod_cast h1.2.1) h2.2.1
        have hsmall_j : 80 * h * Qj ^ 3 < m := by
          have hQj3 : (Qj : ℝ) ^ 3 ≤ 8 * (m : ℝ) ^ ((78 : ℝ) / 100) := by
            have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Qj) hQj_le_Qmax 3
            have h2 : Qmax ^ 3 = 8 * (m : ℝ) ^ ((78 : ℝ) / 100) := by
              dsimp only [Qmax]
              rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ ((26 : ℝ) / 100)) 3, ← Real.rpow_mul hm_pos.le]
              norm_num
            linarith
          have hprod : 80 * (h : ℝ) * (Qj : ℝ) ^ 3 ≤ 640 * (m : ℝ) ^ ((98 : ℝ) / 100) := by
            have h1 := mul_le_mul hh_le_M hQj3 (by positivity) hM_pos.le
            have h2 : M * (8 * (m : ℝ) ^ ((78 : ℝ) / 100)) = 8 * (m : ℝ) ^ ((98 : ℝ) / 100) := by
              dsimp only [M]
              calc
                (m : ℝ) ^ ((1 : ℝ) / 5) * (8 * (m : ℝ) ^ ((78 : ℝ) / 100))
                    = 8 * ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((78 : ℝ) / 100)) := by ring
                _ = 8 * (m : ℝ) ^ ((98 : ℝ) / 100) := by rw [← Real.rpow_add hm_pos]; norm_num
            linarith
          have hlt_m : 640 * (m : ℝ) ^ ((98 : ℝ) / 100) < (m : ℝ) := by
            have h1 := mul_lt_mul_of_pos_right hm640
              (Real.rpow_pos_of_pos hm_pos ((98 : ℝ) / 100))
            have h2 : (m : ℝ) ^ ((1 : ℝ) / 50) * (m : ℝ) ^ ((98 : ℝ) / 100) = (m : ℝ) := by
              rw [← Real.rpow_add hm_pos]
              norm_num
            linarith
          have hfinal_r : (80 * (h : ℝ) * (Qj : ℝ) ^ 3) < (m : ℝ) := lt_of_le_of_lt hprod hlt_m
          exact_mod_cast hfinal_r
        have hdy := dyadic_q_card_le (blk j) (by omega) hQj_pos hsmall_j (by
          intro q hq
          have h1 := Finset.mem_filter.mp hq
          have h2 := Finset.mem_filter.mp h1.1
          exact ⟨h1.2.1, h1.2.2, h2.2.2⟩)
        have hQj_512 : (Qj : ℝ) ^ ((5 : ℝ) / 12) ≤ 2 * (m : ℝ) ^ ((13 : ℝ) / 120) := by
          have h1 := Real.rpow_le_rpow (Nat.cast_nonneg Qj) hQj_le_Qmax (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 12)
          have h2 : Qmax ^ ((5 : ℝ) / 12) =
              (2 : ℝ) ^ ((5 : ℝ) / 12) * (m : ℝ) ^ ((13 : ℝ) / 120) := by
            dsimp only [Qmax]
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hm_pos.le]
            norm_num
          have h2le : (2 : ℝ) ^ ((5 : ℝ) / 12) ≤ 2 := by
            calc
              (2 : ℝ) ^ ((5 : ℝ) / 12) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have h3 := mul_le_mul_of_nonneg_right h2le
            (Real.rpow_nonneg hm_pos.le ((13 : ℝ) / 120))
          linarith
        have hmul_23 : (Qj : ℝ) ^ ((5 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 12) ≤
            2 * (m : ℝ) ^ ((23 : ℝ) / 120) := by
          have h1 := mul_le_mul_of_nonneg_right hQj_512
            (Real.rpow_nonneg hm_pos.le ((1 : ℝ) / 12))
          have h2 : 2 * (m : ℝ) ^ ((13 : ℝ) / 120) * (m : ℝ) ^ ((1 : ℝ) / 12) =
              2 * (m : ℝ) ^ ((23 : ℝ) / 120) := by
            rw [mul_assoc, ← Real.rpow_add hm_pos]
            norm_num
          linarith
        have hm23_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((23 : ℝ) / 120) :=
          Real.one_le_rpow hm1 (by norm_num)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty, Nat.cast_zero]
        positivity
    have hJ_le : (J : ℝ) ≤ 4 * L := by
      have hpow_le : (2 : ℝ) ^ (Nat.log 2 (2 * m)) ≤ 2 * (m : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * m ≠ 0)
      have hlog_le := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow, Real.log_mul (by norm_num) hm_pos.ne'] at hlog_le
      have hlog2_lo : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_hi : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hnat_mul : (Nat.log 2 (2 * m) : ℝ) * ((1 : ℝ) / 2) ≤
          (Nat.log 2 (2 * m) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_lo.le (Nat.cast_nonneg _)
      have hJ_cast : (J : ℝ) = (Nat.log 2 (2 * m) : ℝ) + 1 := by push_cast [J]; ring
      have hL_ge3 : 3 ≤ L := by
        have h32 : Real.exp 3 < (m : ℝ) := by
          have he3 : Real.exp 3 < 21 := by
            have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
              rw [← Real.exp_nat_mul]; norm_num
            rw [h3]
            have hpow : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
              pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
            norm_num at hpow ⊢
            linarith
          have hm32 : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hlog3 := Real.log_lt_log (Real.exp_pos 3) h32
        rw [Real.log_exp] at hlog3
        linarith
      linarith
    have hA_r : (A.card : ℝ) ≤ 36 * L * (m : ℝ) ^ ((23 : ℝ) / 120) := by
      have h1 : (A.card : ℝ) ≤ ∑ j ∈ Finset.range J, ((blk j).card : ℝ) := by
        exact_mod_cast hA_card_le
      have h2 := Finset.sum_le_sum hblk_bound
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right hJ_le
        (by positivity : (0 : ℝ) ≤ 9 * (m : ℝ) ^ ((23 : ℝ) / 120))
      linarith
    have hS_r : (S.ncard : ℝ) ≤ 36 * L * (m : ℝ) ^ ((23 : ℝ) / 120) :=
      le_trans (by exact_mod_cast hS_le_A) hA_r
    have hdiv := div_le_div_of_nonneg_right hS_r hM_pos.le
    have hrew : 36 * L * (m : ℝ) ^ ((23 : ℝ) / 120) / M =
        36 * (L / (m : ℝ) ^ ((1 : ℝ) / 120)) := by
      dsimp only [M]
      have hm120 : 0 < (m : ℝ) ^ ((1 : ℝ) / 120) := by positivity
      rw [div_eq_iff hM_pos.ne']
      have hmul : (m : ℝ) ^ ((23 : ℝ) / 120) * (m : ℝ) ^ ((1 : ℝ) / 120) =
          (m : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_add hm_pos]
        norm_num
      field_simp [hm120.ne']
      exact hmul
    linarith

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_299508_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  have hsum : Tendsto
      (fun m : ℕ =>
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
            2 * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) * Real.sqrt (Real.log (m : ℝ)) < (p : ℝ) ∧
            (p : ℝ) ≤ (m : ℝ) ^ ((21 : ℝ) / (100 : ℝ))} : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) +
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
            (m : ℝ) ^ ((21 : ℝ) / (100 : ℝ)) < (p : ℝ) ∧
            (p : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) / (Real.log (m : ℝ)) ^ (130 : ℕ)} : ℝ) /
            (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) +
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
            (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) / (Real.log (m : ℝ)) ^ (130 : ℕ) < (p : ℝ) ∧
            (p : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) * (Real.log (m : ℝ)) ^ (15 : ℕ)} : ℝ) /
            (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) +
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
            (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) * (Real.log (m : ℝ)) ^ (15 : ℕ) < (p : ℝ) ∧
            (p : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / (100 : ℝ))} : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) +
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
            (m : ℝ) ^ ((37 : ℝ) / (100 : ℝ)) < (p : ℝ)} : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)))
      atTop (𝓝 0) := by
    simpa using (((h1.add h2).add h3).add h4).add high_prime_tendsto_zero
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    set M : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
    set h : ℕ := ⌊M⌋₊
    set T0 : ℝ := 2 * M * Real.sqrt (Real.log (m : ℝ))
    set T1 : ℝ := (m : ℝ) ^ ((21 : ℝ) / (100 : ℝ))
    set T2 : ℝ := (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) / (Real.log (m : ℝ)) ^ (130 : ℕ)
    set T3 : ℝ := (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) * (Real.log (m : ℝ)) ^ (15 : ℕ)
    set T4 : ℝ := (m : ℝ) ^ ((37 : ℝ) / (100 : ℝ))
    set S := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ T0 < (p : ℝ) ∧ M / Real.log (m : ℝ) < ((n / p ^ 2 : ℕ) : ℝ)}
    set S1 := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ T0 < (p : ℝ) ∧ (p : ℝ) ≤ T1}
    set S2 := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ T1 < (p : ℝ) ∧ (p : ℝ) ≤ T2}
    set S3 := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ T2 < (p : ℝ) ∧ (p : ℝ) ≤ T3}
    set S4 := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ T3 < (p : ℝ) ∧ (p : ℝ) ≤ T4}
    set S5 := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ T4 < (p : ℝ)}
    have hfin1 : S1.Finite := (Set.finite_Icc m (m + h)).subset fun n hn => ⟨hn.1, hn.2.1⟩
    have hfin2 : S2.Finite := (Set.finite_Icc m (m + h)).subset fun n hn => ⟨hn.1, hn.2.1⟩
    have hfin3 : S3.Finite := (Set.finite_Icc m (m + h)).subset fun n hn => ⟨hn.1, hn.2.1⟩
    have hfin4 : S4.Finite := (Set.finite_Icc m (m + h)).subset fun n hn => ⟨hn.1, hn.2.1⟩
    have hfin5 : S5.Finite := (Set.finite_Icc m (m + h)).subset fun n hn => ⟨hn.1, hn.2.1⟩
    have hsub : S ⊆ (((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5 := by
      intro n hn
      rcases hn with ⟨hn1, hn2, p, hp, hdvd, hp0, _⟩
      by_cases hle1 : (p : ℝ) ≤ T1
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hn1, hn2, p, hp, hdvd, hp0, hle1⟩)))
      · by_cases hle2 : (p : ℝ) ≤ T2
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hn1, hn2, p, hp, hdvd, lt_of_not_ge hle1, hle2⟩)))
        · by_cases hle3 : (p : ℝ) ≤ T3
          · exact Or.inl (Or.inl (Or.inr ⟨hn1, hn2, p, hp, hdvd, lt_of_not_ge hle2, hle3⟩))
          · by_cases hle4 : (p : ℝ) ≤ T4
            · exact Or.inl (Or.inr ⟨hn1, hn2, p, hp, hdvd, lt_of_not_ge hle3, hle4⟩)
            · exact Or.inr ⟨hn1, hn2, p, hp, hdvd, lt_of_not_ge hle4⟩
    have hcard : S.ncard ≤ S1.ncard + S2.ncard + S3.ncard + S4.ncard + S5.ncard := by
      have hf := (((hfin1.union hfin2).union hfin3).union hfin4).union hfin5
      have hc0 := Set.ncard_le_ncard hsub hf
      have hc1 := Set.ncard_union_le (((S1 ∪ S2) ∪ S3) ∪ S4) S5
      have hc2 := Set.ncard_union_le ((S1 ∪ S2) ∪ S3) S4
      have hc3 := Set.ncard_union_le (S1 ∪ S2) S3
      have hc4 := Set.ncard_union_le S1 S2
      omega
    have hcard_r : (S.ncard : ℝ) ≤
        (S1.ncard : ℝ) + (S2.ncard : ℝ) + (S3.ncard : ℝ) + (S4.ncard : ℝ) + (S5.ncard : ℝ) := by
      exact_mod_cast hcard
    rw [← add_div, ← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hcard_r (Real.rpow_nonneg (Nat.cast_nonneg m) _)

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1
