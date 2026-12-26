import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1.H1 (low-prime window
-- 2 * m^(1/5) * sqrt(log m) < p <= m^(21/100) for k = 5)
-- via elementary 4th divided differences on f(p) = m / p^2, yielding
-- O(m^(97/500) * log m) = o(m^(1/5)).

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H1

open Filter Real Finset
open scoped Topology

private noncomputable def divDiff4 (f : ℝ → ℝ) (x0 x1 x2 x3 x4 : ℝ) : ℝ :=
  f x0 / ((x0 - x1) * (x0 - x2) * (x0 - x3) * (x0 - x4)) +
  f x1 / ((x1 - x0) * (x1 - x2) * (x1 - x3) * (x1 - x4)) +
  f x2 / ((x2 - x0) * (x2 - x1) * (x2 - x3) * (x2 - x4)) +
  f x3 / ((x3 - x0) * (x3 - x1) * (x3 - x2) * (x3 - x4)) +
  f x4 / ((x4 - x0) * (x4 - x1) * (x4 - x2) * (x4 - x3))

private def quarticProd (a b c d t : ℝ) : ℝ :=
  (t - a) * (t - b) * (t - c) * (t - d)

private def quarticProdD1 (a b c d t : ℝ) : ℝ :=
  4 * t ^ 3 - 3 * (a + b + c + d) * t ^ 2 +
  2 * (a * b + a * c + a * d + b * c + b * d + c * d) * t -
  (a * b * c + a * b * d + a * c * d + b * c * d)

private def quarticProdD2 (a b c d t : ℝ) : ℝ :=
  12 * t ^ 2 - 6 * (a + b + c + d) * t +
  2 * (a * b + a * c + a * d + b * c + b * d + c * d)

private def quarticProdD3 (a b c d t : ℝ) : ℝ :=
  24 * t - 6 * (a + b + c + d)

private lemma hasDerivAt_quartic_prod (a b c d t : ℝ) :
    HasDerivAt (quarticProd a b c d) (quarticProdD1 a b c d t) t := by
  have h1 : HasDerivAt (fun x => x - a) 1 t := (hasDerivAt_id t).sub_const a
  have h2 : HasDerivAt (fun x => x - b) 1 t := (hasDerivAt_id t).sub_const b
  have h3 : HasDerivAt (fun x => x - c) 1 t := (hasDerivAt_id t).sub_const c
  have h4 : HasDerivAt (fun x => x - d) 1 t := (hasDerivAt_id t).sub_const d
  have h := ((h1.mul h2).mul h3).mul h4
  exact h.congr_deriv (by simp only [Pi.mul_apply, quarticProdD1]; ring)

private lemma hasDerivAt_quartic_prod_d1 (a b c d t : ℝ) :
    HasDerivAt (quarticProdD1 a b c d) (quarticProdD2 a b c d t) t := by
  have h1 : HasDerivAt (fun x => 4 * x ^ 3) (4 * (3 * t ^ 2)) t :=
    (hasDerivAt_pow 3 t).const_mul 4
  have h2 : HasDerivAt (fun x => 3 * (a + b + c + d) * x ^ 2)
      (3 * (a + b + c + d) * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul (3 * (a + b + c + d))
  have h3 : HasDerivAt (fun x => 2 * (a * b + a * c + a * d + b * c + b * d + c * d) * x)
      (2 * (a * b + a * c + a * d + b * c + b * d + c * d) * 1) t :=
    (hasDerivAt_id t).const_mul (2 * (a * b + a * c + a * d + b * c + b * d + c * d))
  have h := ((h1.sub h2).add h3).sub_const (a * b * c + a * b * d + a * c * d + b * c * d)
  exact h.congr_deriv (by simp only [quarticProdD2]; ring)

private lemma hasDerivAt_quartic_prod_d2 (a b c d t : ℝ) :
    HasDerivAt (quarticProdD2 a b c d) (quarticProdD3 a b c d t) t := by
  have h1 : HasDerivAt (fun x => 12 * x ^ 2) (12 * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul 12
  have h2 : HasDerivAt (fun x => 6 * (a + b + c + d) * x) (6 * (a + b + c + d) * 1) t :=
    (hasDerivAt_id t).const_mul (6 * (a + b + c + d))
  have h := (h1.sub h2).add_const (2 * (a * b + a * c + a * d + b * c + b * d + c * d))
  exact h.congr_deriv (by simp only [quarticProdD3]; ring)

private lemma hasDerivAt_quartic_prod_d3 (a b c d t : ℝ) :
    HasDerivAt (quarticProdD3 a b c d) 24 t := by
  have h1 : HasDerivAt (fun x => 24 * x) (24 * 1) t := (hasDerivAt_id t).const_mul 24
  exact (h1.sub_const (6 * (a + b + c + d))).congr_deriv (by ring)

private lemma exists_fourth_deriv_eq_zero {H H1 H2 H3 H4 : ℝ → ℝ} {x0 x1 x2 x3 x4 : ℝ}
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4)
    (hH1 : ∀ t ∈ Set.Icc x0 x4, HasDerivAt H (H1 t) t)
    (hH2 : ∀ t ∈ Set.Icc x0 x4, HasDerivAt H1 (H2 t) t)
    (hH3 : ∀ t ∈ Set.Icc x0 x4, HasDerivAt H2 (H3 t) t)
    (hH4 : ∀ t ∈ Set.Icc x0 x4, HasDerivAt H3 (H4 t) t)
    (hz0 : H x0 = 0) (hz1 : H x1 = 0) (hz2 : H x2 = 0) (hz3 : H x3 = 0) (hz4 : H x4 = 0) :
    ∃ ξ ∈ Set.Ioo x0 x4, H4 ξ = 0 := by
  have hHc : ContinuousOn H (Set.Icc x0 x4) :=
    fun t ht => (hH1 t ht).continuousAt.continuousWithinAt
  have hH1c : ContinuousOn H1 (Set.Icc x0 x4) :=
    fun t ht => (hH2 t ht).continuousAt.continuousWithinAt
  have hH2c : ContinuousOn H2 (Set.Icc x0 x4) :=
    fun t ht => (hH3 t ht).continuousAt.continuousWithinAt
  have hH3c : ContinuousOn H3 (Set.Icc x0 x4) :=
    fun t ht => (hH4 t ht).continuousAt.continuousWithinAt
  obtain ⟨a1, ha1, ha1_eq⟩ := exists_hasDerivAt_eq_zero h01
    (hHc.mono (Set.Icc_subset_Icc le_rfl (by linarith))) (by linarith)
    (fun t ht => hH1 t ⟨ht.1.le, by linarith [ht.2]⟩)
  obtain ⟨a2, ha2, ha2_eq⟩ := exists_hasDerivAt_eq_zero h12
    (hHc.mono (Set.Icc_subset_Icc (by linarith) (by linarith))) (by linarith)
    (fun t ht => hH1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨a3, ha3, ha3_eq⟩ := exists_hasDerivAt_eq_zero h23
    (hHc.mono (Set.Icc_subset_Icc (by linarith) (by linarith))) (by linarith)
    (fun t ht => hH1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨a4, ha4, ha4_eq⟩ := exists_hasDerivAt_eq_zero h34
    (hHc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)) (by linarith)
    (fun t ht => hH1 t ⟨by linarith [ht.1], ht.2.le⟩)
  have ha12 : a1 < a2 := lt_trans ha1.2 ha2.1
  have ha23 : a2 < a3 := lt_trans ha2.2 ha3.1
  have ha34 : a3 < a4 := lt_trans ha3.2 ha4.1
  obtain ⟨b1, hb1, hb1_eq⟩ := exists_hasDerivAt_eq_zero ha12
    (hH1c.mono (Set.Icc_subset_Icc (by linarith [ha1.1]) (by linarith [ha2.2])))
    (by linarith)
    (fun t ht => hH2 t ⟨by linarith [ha1.1, ht.1], by linarith [ha2.2, ht.2]⟩)
  obtain ⟨b2, hb2, hb2_eq⟩ := exists_hasDerivAt_eq_zero ha23
    (hH1c.mono (Set.Icc_subset_Icc (by linarith [ha2.1]) (by linarith [ha3.2])))
    (by linarith)
    (fun t ht => hH2 t ⟨by linarith [ha2.1, ht.1], by linarith [ha3.2, ht.2]⟩)
  obtain ⟨b3, hb3, hb3_eq⟩ := exists_hasDerivAt_eq_zero ha34
    (hH1c.mono (Set.Icc_subset_Icc (by linarith [ha3.1]) (by linarith [ha4.2])))
    (by linarith)
    (fun t ht => hH2 t ⟨by linarith [ha3.1, ht.1], by linarith [ha4.2, ht.2]⟩)
  have hb12 : b1 < b2 := lt_trans hb1.2 hb2.1
  have hb23 : b2 < b3 := lt_trans hb2.2 hb3.1
  obtain ⟨u1, hu1, hu1_eq⟩ := exists_hasDerivAt_eq_zero hb12
    (hH2c.mono (Set.Icc_subset_Icc (by linarith [ha1.1, hb1.1]) (by linarith [ha3.2, hb2.2])))
    (by linarith)
    (fun t ht => hH3 t ⟨by linarith [ha1.1, hb1.1, ht.1], by linarith [ha3.2, hb2.2, ht.2]⟩)
  obtain ⟨u2, hu2, hu2_eq⟩ := exists_hasDerivAt_eq_zero hb23
    (hH2c.mono (Set.Icc_subset_Icc (by linarith [ha2.1, hb2.1]) (by linarith [ha4.2, hb3.2])))
    (by linarith)
    (fun t ht => hH3 t ⟨by linarith [ha2.1, hb2.1, ht.1], by linarith [ha4.2, hb3.2, ht.2]⟩)
  have hu12 : u1 < u2 := lt_trans hu1.2 hu2.1
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_zero hu12
    (hH3c.mono (Set.Icc_subset_Icc (by linarith [ha1.1, hb1.1, hu1.1])
      (by linarith [ha4.2, hb3.2, hu2.2])))
    (by linarith)
    (fun t ht => hH4 t ⟨by linarith [ha1.1, hb1.1, hu1.1, ht.1],
      by linarith [ha4.2, hb3.2, hu2.2, ht.2]⟩)
  exact ⟨ξ, ⟨by linarith [ha1.1, hb1.1, hu1.1, hξ.1],
    by linarith [ha4.2, hb3.2, hu2.2, hξ.2]⟩, hξ_eq⟩

private lemma exists_divDiff4_eq {f f1 f2 f3 f4 : ℝ → ℝ} {x0 x1 x2 x3 x4 : ℝ}
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4)
    (hf1 : ∀ t ∈ Set.Icc x0 x4, HasDerivAt f (f1 t) t)
    (hf2 : ∀ t ∈ Set.Icc x0 x4, HasDerivAt f1 (f2 t) t)
    (hf3 : ∀ t ∈ Set.Icc x0 x4, HasDerivAt f2 (f3 t) t)
    (hf4 : ∀ t ∈ Set.Icc x0 x4, HasDerivAt f3 (f4 t) t) :
    ∃ ξ ∈ Set.Ioo x0 x4, divDiff4 f x0 x1 x2 x3 x4 = f4 ξ / 24 := by
  set c0 := f x0 / ((x0 - x1) * (x0 - x2) * (x0 - x3) * (x0 - x4))
  set c1 := f x1 / ((x1 - x0) * (x1 - x2) * (x1 - x3) * (x1 - x4))
  set c2 := f x2 / ((x2 - x0) * (x2 - x1) * (x2 - x3) * (x2 - x4))
  set c3 := f x3 / ((x3 - x0) * (x3 - x1) * (x3 - x2) * (x3 - x4))
  set c4 := f x4 / ((x4 - x0) * (x4 - x1) * (x4 - x2) * (x4 - x3))
  let P : ℝ → ℝ := fun t =>
    c0 * quarticProd x1 x2 x3 x4 t + c1 * quarticProd x0 x2 x3 x4 t +
    c2 * quarticProd x0 x1 x3 x4 t + c3 * quarticProd x0 x1 x2 x4 t +
    c4 * quarticProd x0 x1 x2 x3 t
  let P1 : ℝ → ℝ := fun t =>
    c0 * quarticProdD1 x1 x2 x3 x4 t + c1 * quarticProdD1 x0 x2 x3 x4 t +
    c2 * quarticProdD1 x0 x1 x3 x4 t + c3 * quarticProdD1 x0 x1 x2 x4 t +
    c4 * quarticProdD1 x0 x1 x2 x3 t
  let P2 : ℝ → ℝ := fun t =>
    c0 * quarticProdD2 x1 x2 x3 x4 t + c1 * quarticProdD2 x0 x2 x3 x4 t +
    c2 * quarticProdD2 x0 x1 x3 x4 t + c3 * quarticProdD2 x0 x1 x2 x4 t +
    c4 * quarticProdD2 x0 x1 x2 x3 t
  let P3 : ℝ → ℝ := fun t =>
    c0 * quarticProdD3 x1 x2 x3 x4 t + c1 * quarticProdD3 x0 x2 x3 x4 t +
    c2 * quarticProdD3 x0 x1 x3 x4 t + c3 * quarticProdD3 x0 x1 x2 x4 t +
    c4 * quarticProdD3 x0 x1 x2 x3 t
  have hP1 : ∀ t, HasDerivAt P (P1 t) t := fun t =>
    ((((hasDerivAt_quartic_prod x1 x2 x3 x4 t).const_mul c0).add
      ((hasDerivAt_quartic_prod x0 x2 x3 x4 t).const_mul c1)).add
      ((hasDerivAt_quartic_prod x0 x1 x3 x4 t).const_mul c2)).add
      ((hasDerivAt_quartic_prod x0 x1 x2 x4 t).const_mul c3) |>.add
      ((hasDerivAt_quartic_prod x0 x1 x2 x3 t).const_mul c4)
  have hP2 : ∀ t, HasDerivAt P1 (P2 t) t := fun t =>
    ((((hasDerivAt_quartic_prod_d1 x1 x2 x3 x4 t).const_mul c0).add
      ((hasDerivAt_quartic_prod_d1 x0 x2 x3 x4 t).const_mul c1)).add
      ((hasDerivAt_quartic_prod_d1 x0 x1 x3 x4 t).const_mul c2)).add
      ((hasDerivAt_quartic_prod_d1 x0 x1 x2 x4 t).const_mul c3) |>.add
      ((hasDerivAt_quartic_prod_d1 x0 x1 x2 x3 t).const_mul c4)
  have hP3 : ∀ t, HasDerivAt P2 (P3 t) t := fun t =>
    ((((hasDerivAt_quartic_prod_d2 x1 x2 x3 x4 t).const_mul c0).add
      ((hasDerivAt_quartic_prod_d2 x0 x2 x3 x4 t).const_mul c1)).add
      ((hasDerivAt_quartic_prod_d2 x0 x1 x3 x4 t).const_mul c2)).add
      ((hasDerivAt_quartic_prod_d2 x0 x1 x2 x4 t).const_mul c3) |>.add
      ((hasDerivAt_quartic_prod_d2 x0 x1 x2 x3 t).const_mul c4)
  have hP4 : ∀ t, HasDerivAt P3 (24 * (c0 + c1 + c2 + c3 + c4)) t := by
    intro t
    have h := ((((hasDerivAt_quartic_prod_d3 x1 x2 x3 x4 t).const_mul c0).add
      ((hasDerivAt_quartic_prod_d3 x0 x2 x3 x4 t).const_mul c1)).add
      ((hasDerivAt_quartic_prod_d3 x0 x1 x3 x4 t).const_mul c2)).add
      ((hasDerivAt_quartic_prod_d3 x0 x1 x2 x4 t).const_mul c3) |>.add
      ((hasDerivAt_quartic_prod_d3 x0 x1 x2 x3 t).const_mul c4)
    exact h.congr_deriv (by ring)
  have hHx0 : f x0 - P x0 = 0 := by
    have hd : (x0 - x1) * (x0 - x2) * (x0 - x3) * (x0 - x4) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;> linarith
    dsimp only [P, quarticProd, c0]
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    rw [div_mul_cancel₀ _ hd, sub_self]
  have hHx1 : f x1 - P x1 = 0 := by
    have hd : (x1 - x0) * (x1 - x2) * (x1 - x3) * (x1 - x4) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;> linarith
    dsimp only [P, quarticProd, c1]
    simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add]
    rw [div_mul_cancel₀ _ hd, sub_self]
  have hHx2 : f x2 - P x2 = 0 := by
    have hd : (x2 - x0) * (x2 - x1) * (x2 - x3) * (x2 - x4) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;> linarith
    dsimp only [P, quarticProd, c2]
    simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add]
    rw [div_mul_cancel₀ _ hd, sub_self]
  have hHx3 : f x3 - P x3 = 0 := by
    have hd : (x3 - x0) * (x3 - x1) * (x3 - x2) * (x3 - x4) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;> linarith
    dsimp only [P, quarticProd, c3]
    simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add]
    rw [div_mul_cancel₀ _ hd, sub_self]
  have hHx4 : f x4 - P x4 = 0 := by
    have hd : (x4 - x0) * (x4 - x1) * (x4 - x2) * (x4 - x3) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;> linarith
    dsimp only [P, quarticProd, c4]
    simp only [sub_self, mul_zero, add_zero, zero_add]
    rw [div_mul_cancel₀ _ hd, sub_self]
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_fourth_deriv_eq_zero h01 h12 h23 h34
    (fun t ht => (hf1 t ht).sub (hP1 t))
    (fun t ht => (hf2 t ht).sub (hP2 t))
    (fun t ht => (hf3 t ht).sub (hP3 t))
    (fun t ht => (hf4 t ht).sub (hP4 t))
    hHx0 hHx1 hHx2 hHx3 hHx4
  refine ⟨ξ, hξ, ?_⟩
  have hdd : divDiff4 f x0 x1 x2 x3 x4 = c0 + c1 + c2 + c3 + c4 := rfl
  rw [hdd]
  linarith

private lemma divDiff4_inv_sq_bounds {m P x0 x1 x2 x3 x4 : ℝ}
    (hm : 0 < m) (hP : 0 < P)
    (hP0 : P ≤ x0) (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4)
    (h4P : x4 ≤ 2 * P) :
    5 * m / (64 * P ^ 6) ≤ divDiff4 (fun t => m / t ^ 2) x0 x1 x2 x3 x4 ∧
    divDiff4 (fun t => m / t ^ 2) x0 x1 x2 x3 x4 ≤ 5 * m / P ^ 6 := by
  let f : ℝ → ℝ := fun t => m / t ^ 2
  let f1 : ℝ → ℝ := fun t => -2 * m * t ^ (-3 : ℤ)
  let f2 : ℝ → ℝ := fun t => 6 * m * t ^ (-4 : ℤ)
  let f3 : ℝ → ℝ := fun t => -24 * m * t ^ (-5 : ℤ)
  let f4 : ℝ → ℝ := fun t => 120 * m * t ^ (-6 : ℤ)
  have ht_pos : ∀ t ∈ Set.Icc x0 x4, 0 < t := fun t ht => lt_of_lt_of_le hP (hP0.trans ht.1)
  have hf_eq : ∀ t : ℝ, f t = m * t ^ (-2 : ℤ) := by
    intro t
    dsimp only [f]
    rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hf1 : ∀ t ∈ Set.Icc x0 x4, HasDerivAt f (f1 t) t := by
    intro t ht
    have h := (hasDerivAt_zpow (-2 : ℤ) t (Or.inl (ht_pos t ht).ne')).const_mul m
    have hfun : (fun x => m * x ^ (-2 : ℤ)) = f := funext fun x => (hf_eq x).symm
    rw [hfun] at h
    exact h.congr_deriv (by dsimp only [f1]; norm_num; ring)
  have hf2 : ∀ t ∈ Set.Icc x0 x4, HasDerivAt f1 (f2 t) t := by
    intro t ht
    have h := (hasDerivAt_zpow (-3 : ℤ) t (Or.inl (ht_pos t ht).ne')).const_mul (-2 * m)
    exact h.congr_deriv (by dsimp only [f2]; norm_num; ring)
  have hf3 : ∀ t ∈ Set.Icc x0 x4, HasDerivAt f2 (f3 t) t := by
    intro t ht
    have h := (hasDerivAt_zpow (-4 : ℤ) t (Or.inl (ht_pos t ht).ne')).const_mul (6 * m)
    exact h.congr_deriv (by dsimp only [f3]; norm_num; ring)
  have hf4 : ∀ t ∈ Set.Icc x0 x4, HasDerivAt f3 (f4 t) t := by
    intro t ht
    have h := (hasDerivAt_zpow (-5 : ℤ) t (Or.inl (ht_pos t ht).ne')).const_mul (-24 * m)
    exact h.congr_deriv (by dsimp only [f4]; norm_num; ring)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_divDiff4_eq h01 h12 h23 h34 hf1 hf2 hf3 hf4
  have hP_le_ξ : P ≤ ξ := hP0.trans hξ.1.le
  have hξ_le_2P : ξ ≤ 2 * P := hξ.2.le.trans h4P
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hP hP_le_ξ
  have hf4_val : f4 ξ / 24 = 5 * m / ξ ^ 6 := by
    dsimp only [f4]
    rw [zpow_neg, zpow_ofNat]
    field_simp [hξ_pos.ne']
    ring
  rw [hξ_eq, hf4_val]
  have hpow_lo : P ^ 6 ≤ ξ ^ 6 := pow_le_pow_left₀ hP.le hP_le_ξ 6
  have hpow_hi : ξ ^ 6 ≤ 64 * P ^ 6 := by
    have h1 := pow_le_pow_left₀ hξ_pos.le hξ_le_2P 6
    linarith [show (2 * P) ^ 6 = 64 * P ^ 6 by ring]
  constructor
  · exact div_le_div_of_nonneg_left (by positivity) (pow_pos hξ_pos 6) hpow_hi
  · exact div_le_div_of_nonneg_left (by positivity) (pow_pos hP 6) hpow_lo

private lemma divDiff4_clear_denom (p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : ℝ)
    (hd0 : (p0 - p1) * (p0 - p2) * (p0 - p3) * (p0 - p4) ≠ 0)
    (hd1 : (p1 - p0) * (p1 - p2) * (p1 - p3) * (p1 - p4) ≠ 0)
    (hd2 : (p2 - p0) * (p2 - p1) * (p2 - p3) * (p2 - p4) ≠ 0)
    (hd3 : (p3 - p0) * (p3 - p1) * (p3 - p2) * (p3 - p4) ≠ 0)
    (hd4 : (p4 - p0) * (p4 - p1) * (p4 - p2) * (p4 - p3) ≠ 0) :
    q0 * ((p2 - p1) * (p3 - p1) * (p4 - p1) * (p3 - p2) * (p4 - p2) * (p4 - p3)) -
    q1 * ((p2 - p0) * (p3 - p0) * (p4 - p0) * (p3 - p2) * (p4 - p2) * (p4 - p3)) +
    q2 * ((p1 - p0) * (p3 - p0) * (p4 - p0) * (p3 - p1) * (p4 - p1) * (p4 - p3)) -
    q3 * ((p1 - p0) * (p2 - p0) * (p4 - p0) * (p2 - p1) * (p4 - p1) * (p4 - p2)) +
    q4 * ((p1 - p0) * (p2 - p0) * (p3 - p0) * (p2 - p1) * (p3 - p1) * (p3 - p2)) =
    ((p1 - p0) * (p2 - p0) * (p3 - p0) * (p4 - p0) * (p2 - p1) *
      (p3 - p1) * (p4 - p1) * (p3 - p2) * (p4 - p2) * (p4 - p3)) *
    (q0 / ((p0 - p1) * (p0 - p2) * (p0 - p3) * (p0 - p4)) +
     q1 / ((p1 - p0) * (p1 - p2) * (p1 - p3) * (p1 - p4)) +
     q2 / ((p2 - p0) * (p2 - p1) * (p2 - p3) * (p2 - p4)) +
     q3 / ((p3 - p0) * (p3 - p1) * (p3 - p2) * (p3 - p4)) +
     q4 / ((p4 - p0) * (p4 - p1) * (p4 - p2) * (p4 - p3))) := by
  set W := (p1 - p0) * (p2 - p0) * (p3 - p0) * (p4 - p0) * (p2 - p1) *
    (p3 - p1) * (p4 - p1) * (p3 - p2) * (p4 - p2) * (p4 - p3)
  have hW0 : W = ((p0 - p1) * (p0 - p2) * (p0 - p3) * (p0 - p4)) *
      ((p2 - p1) * (p3 - p1) * (p4 - p1) * (p3 - p2) * (p4 - p2) * (p4 - p3)) := by
    dsimp only [W]; ring
  have hW1 : W = ((p1 - p0) * (p1 - p2) * (p1 - p3) * (p1 - p4)) *
      (-((p2 - p0) * (p3 - p0) * (p4 - p0) * (p3 - p2) * (p4 - p2) * (p4 - p3))) := by
    dsimp only [W]; ring
  have hW2 : W = ((p2 - p0) * (p2 - p1) * (p2 - p3) * (p2 - p4)) *
      ((p1 - p0) * (p3 - p0) * (p4 - p0) * (p3 - p1) * (p4 - p1) * (p4 - p3)) := by
    dsimp only [W]; ring
  have hW3 : W = ((p3 - p0) * (p3 - p1) * (p3 - p2) * (p3 - p4)) *
      (-((p1 - p0) * (p2 - p0) * (p4 - p0) * (p2 - p1) * (p4 - p1) * (p4 - p2))) := by
    dsimp only [W]; ring
  have hW4 : W = ((p4 - p0) * (p4 - p1) * (p4 - p2) * (p4 - p3)) *
      ((p1 - p0) * (p2 - p0) * (p3 - p0) * (p2 - p1) * (p3 - p1) * (p3 - p2)) := by
    dsimp only [W]; ring
  have ht0 : W * (q0 / ((p0 - p1) * (p0 - p2) * (p0 - p3) * (p0 - p4))) =
      q0 * ((p2 - p1) * (p3 - p1) * (p4 - p1) * (p3 - p2) * (p4 - p2) * (p4 - p3)) := by
    rw [hW0, mul_comm ((p0 - p1) * (p0 - p2) * (p0 - p3) * (p0 - p4)), mul_assoc,
      mul_div_cancel₀ _ hd0]; ring
  have ht1 : W * (q1 / ((p1 - p0) * (p1 - p2) * (p1 - p3) * (p1 - p4))) =
      -(q1 * ((p2 - p0) * (p3 - p0) * (p4 - p0) * (p3 - p2) * (p4 - p2) * (p4 - p3))) := by
    rw [hW1, mul_comm ((p1 - p0) * (p1 - p2) * (p1 - p3) * (p1 - p4)), mul_assoc,
      mul_div_cancel₀ _ hd1]; ring
  have ht2 : W * (q2 / ((p2 - p0) * (p2 - p1) * (p2 - p3) * (p2 - p4))) =
      q2 * ((p1 - p0) * (p3 - p0) * (p4 - p0) * (p3 - p1) * (p4 - p1) * (p4 - p3)) := by
    rw [hW2, mul_comm ((p2 - p0) * (p2 - p1) * (p2 - p3) * (p2 - p4)), mul_assoc,
      mul_div_cancel₀ _ hd2]; ring
  have ht3 : W * (q3 / ((p3 - p0) * (p3 - p1) * (p3 - p2) * (p3 - p4))) =
      -(q3 * ((p1 - p0) * (p2 - p0) * (p4 - p0) * (p2 - p1) * (p4 - p1) * (p4 - p2))) := by
    rw [hW3, mul_comm ((p3 - p0) * (p3 - p1) * (p3 - p2) * (p3 - p4)), mul_assoc,
      mul_div_cancel₀ _ hd3]; ring
  have ht4 : W * (q4 / ((p4 - p0) * (p4 - p1) * (p4 - p2) * (p4 - p3))) =
      q4 * ((p1 - p0) * (p2 - p0) * (p3 - p0) * (p2 - p1) * (p3 - p1) * (p3 - p2)) := by
    rw [hW4, mul_comm ((p4 - p0) * (p4 - p1) * (p4 - p2) * (p4 - p3)), mul_assoc,
      mul_div_cancel₀ _ hd4]; ring
  rw [mul_add, mul_add, mul_add, mul_add, ht0, ht1, ht2, ht3, ht4]
  ring

private lemma fourth_diff_p_gap {m h P s p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : ℕ}
    (hm : 1 ≤ m) (hP : 1 ≤ P) (hs : 1 ≤ s)
    (hstep : 64 * h * P ^ 4 < m * s ^ 4)
    (hP0 : P ≤ p0) (h01 : p0 + s ≤ p1) (h12 : p1 + s ≤ p2) (h23 : p2 + s ≤ p3)
    (h34 : p3 + s ≤ p4) (h4P : p4 ≤ 2 * P)
    (hq0_lo : m ≤ q0 * p0 ^ 2) (hq0_hi : q0 * p0 ^ 2 ≤ m + h)
    (hq1_lo : m ≤ q1 * p1 ^ 2) (hq1_hi : q1 * p1 ^ 2 ≤ m + h)
    (hq2_lo : m ≤ q2 * p2 ^ 2) (hq2_hi : q2 * p2 ^ 2 ≤ m + h)
    (hq3_lo : m ≤ q3 * p3 ^ 2) (hq3_hi : q3 * p3 ^ 2 ≤ m + h)
    (hq4_lo : m ≤ q4 * p4 ^ 2) (hq4_hi : q4 * p4 ^ 2 ≤ m + h) :
    (P : ℝ) ^ 6 ≤ 10 * (m : ℝ) * ((p4 - p0 : ℕ) : ℝ) ^ 10 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hP0_r : (P : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hP0
  have h01_r : (p0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (by omega : p0 < p1)
  have h12_r : (p1 : ℝ) < (p2 : ℝ) := by exact_mod_cast (by omega : p1 < p2)
  have h23_r : (p2 : ℝ) < (p3 : ℝ) := by exact_mod_cast (by omega : p2 < p3)
  have h34_r : (p3 : ℝ) < (p4 : ℝ) := by exact_mod_cast (by omega : p3 < p4)
  have h4P_r : (p4 : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast h4P
  have happrox : ∀ (p q : ℕ), P ≤ p → m ≤ q * p ^ 2 → q * p ^ 2 ≤ m + h →
      0 ≤ (q : ℝ) - (m : ℝ) / (p : ℝ) ^ 2 ∧
      (q : ℝ) - (m : ℝ) / (p : ℝ) ^ 2 ≤ (h : ℝ) / (P : ℝ) ^ 2 := by
    intro p q hPp hlo hhi
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hP_pos (by exact_mod_cast hPp)
    constructor
    · rw [sub_nonneg, div_le_iff₀ (pow_pos hp_pos 2)]
      exact_mod_cast hlo
    · have h1 : (q : ℝ) - (m : ℝ) / (p : ℝ) ^ 2 ≤ (h : ℝ) / (p : ℝ) ^ 2 := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (pow_pos hp_pos 2)]
        have : (q : ℝ) * (p : ℝ) ^ 2 ≤ (m : ℝ) + (h : ℝ) := by exact_mod_cast hhi
        linarith
      exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg h) (pow_pos hP_pos 2)
        (pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hPp) 2))
  have hε0 := happrox p0 q0 hP0 hq0_lo hq0_hi
  have hε1 := happrox p1 q1 (by omega) hq1_lo hq1_hi
  have hε2 := happrox p2 q2 (by omega) hq2_lo hq2_hi
  have hε3 := happrox p3 q3 (by omega) hq3_lo hq3_hi
  have hε4 := happrox p4 q4 (by omega) hq4_lo hq4_hi
  set ε0 := (q0 : ℝ) - (m : ℝ) / (p0 : ℝ) ^ 2
  set ε1 := (q1 : ℝ) - (m : ℝ) / (p1 : ℝ) ^ 2
  set ε2 := (q2 : ℝ) - (m : ℝ) / (p2 : ℝ) ^ 2
  set ε3 := (q3 : ℝ) - (m : ℝ) / (p3 : ℝ) ^ 2
  set ε4 := (q4 : ℝ) - (m : ℝ) / (p4 : ℝ) ^ 2
  set d0 := ((p0 : ℝ) - (p1 : ℝ)) * ((p0 : ℝ) - (p2 : ℝ)) * ((p0 : ℝ) - (p3 : ℝ)) * ((p0 : ℝ) - (p4 : ℝ))
  set d1 := ((p1 : ℝ) - (p0 : ℝ)) * ((p1 : ℝ) - (p2 : ℝ)) * ((p1 : ℝ) - (p3 : ℝ)) * ((p1 : ℝ) - (p4 : ℝ))
  set d2 := ((p2 : ℝ) - (p0 : ℝ)) * ((p2 : ℝ) - (p1 : ℝ)) * ((p2 : ℝ) - (p3 : ℝ)) * ((p2 : ℝ) - (p4 : ℝ))
  set d3 := ((p3 : ℝ) - (p0 : ℝ)) * ((p3 : ℝ) - (p1 : ℝ)) * ((p3 : ℝ) - (p2 : ℝ)) * ((p3 : ℝ) - (p4 : ℝ))
  set d4 := ((p4 : ℝ) - (p0 : ℝ)) * ((p4 : ℝ) - (p1 : ℝ)) * ((p4 : ℝ) - (p2 : ℝ)) * ((p4 : ℝ) - (p3 : ℝ))
  have habs_ges : ∀ a b : ℕ, a + s ≤ b → (s : ℝ) ≤ |(b : ℝ) - (a : ℝ)| ∧ (s : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
    intro a b hab
    have h1 : (s : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : (a : ℝ) + (s : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    rw [abs_of_pos (by linarith), abs_sub_comm, abs_of_pos (by linarith)]
    exact ⟨h1, h1⟩
  have hprod4_ge : ∀ x y z w : ℝ, (s : ℝ) ≤ x → (s : ℝ) ≤ y → (s : ℝ) ≤ z → (s : ℝ) ≤ w →
      (s : ℝ) ^ 4 ≤ x * y * z * w := by
    intro x y z w hx hy hz hw
    have hxy : (s : ℝ) ^ 2 ≤ x * y := by
      rw [sq]; exact mul_le_mul hx hy hs_pos.le (hs_pos.le.trans hx)
    have hzw : (s : ℝ) ^ 2 ≤ z * w := by
      rw [sq]; exact mul_le_mul hz hw hs_pos.le (hs_pos.le.trans hz)
    have := mul_le_mul hxy hzw (sq_nonneg (s : ℝ)) (mul_nonneg (hs_pos.le.trans hx) (hs_pos.le.trans hy))
    linarith [show (s : ℝ) ^ 2 * (s : ℝ) ^ 2 = (s : ℝ) ^ 4 by ring,
      show (x * y) * (z * w) = x * y * z * w by ring]
  have hd0_ge : (s : ℝ) ^ 4 ≤ |d0| := by
    dsimp only [d0]; rw [abs_mul, abs_mul, abs_mul]
    exact hprod4_ge _ _ _ _ (habs_ges p0 p1 h01).2 (habs_ges p0 p2 (by omega)).2
      (habs_ges p0 p3 (by omega)).2 (habs_ges p0 p4 (by omega)).2
  have hd1_ge : (s : ℝ) ^ 4 ≤ |d1| := by
    dsimp only [d1]; rw [abs_mul, abs_mul, abs_mul]
    exact hprod4_ge _ _ _ _ (habs_ges p0 p1 h01).1 (habs_ges p1 p2 h12).2
      (habs_ges p1 p3 (by omega)).2 (habs_ges p1 p4 (by omega)).2
  have hd2_ge : (s : ℝ) ^ 4 ≤ |d2| := by
    dsimp only [d2]; rw [abs_mul, abs_mul, abs_mul]
    exact hprod4_ge _ _ _ _ (habs_ges p0 p2 (by omega)).1 (habs_ges p1 p2 h12).1
      (habs_ges p2 p3 h23).2 (habs_ges p2 p4 (by omega)).2
  have hd3_ge : (s : ℝ) ^ 4 ≤ |d3| := by
    dsimp only [d3]; rw [abs_mul, abs_mul, abs_mul]
    exact hprod4_ge _ _ _ _ (habs_ges p0 p3 (by omega)).1 (habs_ges p1 p3 (by omega)).1
      (habs_ges p2 p3 h23).1 (habs_ges p3 p4 h34).2
  have hd4_ge : (s : ℝ) ^ 4 ≤ |d4| := by
    dsimp only [d4]; rw [abs_mul, abs_mul, abs_mul]
    exact hprod4_ge _ _ _ _ (habs_ges p0 p4 (by omega)).1 (habs_ges p1 p4 (by omega)).1
      (habs_ges p2 p4 (by omega)).1 (habs_ges p3 p4 h34).1
  set Qdd := (q0 : ℝ) / d0 + (q1 : ℝ) / d1 + (q2 : ℝ) / d2 + (q3 : ℝ) / d3 + (q4 : ℝ) / d4
  set Fdd := divDiff4 (fun t => (m : ℝ) / t ^ 2) (p0 : ℝ) (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ)
  set Edd := ε0 / d0 + ε1 / d1 + ε2 / d2 + ε3 / d3 + ε4 / d4
  have hsplit : Qdd = Fdd + Edd := by
    dsimp only [Qdd, Fdd, Edd, divDiff4, ε0, ε1, ε2, ε3, ε4, d0, d1, d2, d3, d4]
    ring
  have hEdd_le : |Edd| ≤ 5 * (h : ℝ) / ((P : ℝ) ^ 2 * (s : ℝ) ^ 4) := by
    have hterm : ∀ ε d : ℝ, 0 ≤ ε → ε ≤ (h : ℝ) / (P : ℝ) ^ 2 → (s : ℝ) ^ 4 ≤ |d| →
        |ε / d| ≤ (h : ℝ) / ((P : ℝ) ^ 2 * (s : ℝ) ^ 4) := by
      intro ε d hε0' hεhi hd
      rw [abs_div, abs_of_nonneg hε0']
      calc
        ε / |d| ≤ ε / (s : ℝ) ^ 4 := div_le_div_of_nonneg_left hε0' (pow_pos hs_pos 4) hd
        _ ≤ ((h : ℝ) / (P : ℝ) ^ 2) / (s : ℝ) ^ 4 := div_le_div_of_nonneg_right hεhi (by positivity)
        _ = (h : ℝ) / ((P : ℝ) ^ 2 * (s : ℝ) ^ 4) := by rw [div_div]
    have t0 := hterm ε0 d0 hε0.1 hε0.2 hd0_ge
    have t1 := hterm ε1 d1 hε1.1 hε1.2 hd1_ge
    have t2 := hterm ε2 d2 hε2.1 hε2.2 hd2_ge
    have t3 := hterm ε3 d3 hε3.1 hε3.2 hd3_ge
    have t4 := hterm ε4 d4 hε4.1 hε4.2 hd4_ge
    have h1 := abs_add_le (ε0 / d0 + ε1 / d1 + ε2 / d2 + ε3 / d3) (ε4 / d4)
    have h2 := abs_add_le (ε0 / d0 + ε1 / d1 + ε2 / d2) (ε3 / d3)
    have h3 := abs_add_le (ε0 / d0 + ε1 / d1) (ε2 / d2)
    have h4 := abs_add_le (ε0 / d0) (ε1 / d1)
    have h5 : 5 * ((h : ℝ) / ((P : ℝ) ^ 2 * (s : ℝ) ^ 4)) =
        5 * (h : ℝ) / ((P : ℝ) ^ 2 * (s : ℝ) ^ 4) := by ring
    linarith
  have hF := divDiff4_inv_sq_bounds hm_pos hP_pos hP0_r h01_r h12_r h23_r h34_r h4P_r
  have herr_lt : 5 * (h : ℝ) / ((P : ℝ) ^ 2 * (s : ℝ) ^ 4) < 5 * (m : ℝ) / (64 * (P : ℝ) ^ 6) := by
    have hstep_r : 64 * (h : ℝ) * (P : ℝ) ^ 4 < (m : ℝ) * (s : ℝ) ^ 4 := by exact_mod_cast hstep
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : 5 * (h : ℝ) * (64 * (P : ℝ) ^ 6) =
        5 * (P : ℝ) ^ 2 * (64 * (h : ℝ) * (P : ℝ) ^ 4) := by ring
    have h2 : 5 * (m : ℝ) * ((P : ℝ) ^ 2 * (s : ℝ) ^ 4) =
        5 * (P : ℝ) ^ 2 * ((m : ℝ) * (s : ℝ) ^ 4) := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hstep_r (by positivity)
  have hQdd_pos : 0 < Qdd := by
    have hE_ge : -(5 * (h : ℝ) / ((P : ℝ) ^ 2 * (s : ℝ) ^ 4)) ≤ Edd := by linarith [neg_abs_le Edd]
    linarith [hF.1]
  have hQdd_hi : Qdd ≤ 10 * (m : ℝ) / (P : ℝ) ^ 6 := by
    have hE_le : Edd ≤ 5 * (h : ℝ) / ((P : ℝ) ^ 2 * (s : ℝ) ^ 4) := (le_abs_self Edd).trans hEdd_le
    have hpos : 0 ≤ (m : ℝ) / (P : ℝ) ^ 6 := by positivity
    have h564 : 5 * (m : ℝ) / (64 * (P : ℝ) ^ 6) = (5 / 64 : ℝ) * ((m : ℝ) / (P : ℝ) ^ 6) := by ring
    have h5 : 5 * (m : ℝ) / (P : ℝ) ^ 6 = 5 * ((m : ℝ) / (P : ℝ) ^ 6) := by ring
    have h10 : 10 * (m : ℝ) / (P : ℝ) ^ 6 = 10 * ((m : ℝ) / (P : ℝ) ^ 6) := by ring
    linarith [hF.2]
  set a01 : ℤ := (p1 : ℤ) - (p0 : ℤ)
  set a02 : ℤ := (p2 : ℤ) - (p0 : ℤ)
  set a03 : ℤ := (p3 : ℤ) - (p0 : ℤ)
  set a04 : ℤ := (p4 : ℤ) - (p0 : ℤ)
  set a12 : ℤ := (p2 : ℤ) - (p1 : ℤ)
  set a13 : ℤ := (p3 : ℤ) - (p1 : ℤ)
  set a14 : ℤ := (p4 : ℤ) - (p1 : ℤ)
  set a23 : ℤ := (p3 : ℤ) - (p2 : ℤ)
  set a24 : ℤ := (p4 : ℤ) - (p2 : ℤ)
  set a34 : ℤ := (p4 : ℤ) - (p3 : ℤ)
  set W : ℤ := a01 * a02 * a03 * a04 * a12 * a13 * a14 * a23 * a24 * a34
  set D : ℤ :=
    (q0 : ℤ) * (a12 * a13 * a14 * a23 * a24 * a34) -
    (q1 : ℤ) * (a02 * a03 * a04 * a23 * a24 * a34) +
    (q2 : ℤ) * (a01 * a03 * a04 * a13 * a14 * a34) -
    (q3 : ℤ) * (a01 * a02 * a04 * a12 * a14 * a24) +
    (q4 : ℤ) * (a01 * a02 * a03 * a12 * a13 * a23)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by
    have : 0 < W := by
      have ha01 : 0 < a01 := by omega
      have ha02 : 0 < a02 := by omega
      have ha03 : 0 < a03 := by omega
      have ha04 : 0 < a04 := by omega
      have ha12 : 0 < a12 := by omega
      have ha13 : 0 < a13 := by omega
      have ha14 : 0 < a14 := by omega
      have ha23 : 0 < a23 := by omega
      have ha24 : 0 < a24 := by omega
      have ha34 : 0 < a34 := by omega
      positivity
    exact_mod_cast this
  have hD_eq : (D : ℝ) = (W : ℝ) * Qdd := by
    have hs4_pos : (0 : ℝ) < (s : ℝ) ^ 4 := pow_pos hs_pos 4
    have hd0_ne : d0 ≠ 0 := fun h => by rw [h, abs_zero] at hd0_ge; linarith
    have hd1_ne : d1 ≠ 0 := fun h => by rw [h, abs_zero] at hd1_ge; linarith
    have hd2_ne : d2 ≠ 0 := fun h => by rw [h, abs_zero] at hd2_ge; linarith
    have hd3_ne : d3 ≠ 0 := fun h => by rw [h, abs_zero] at hd3_ge; linarith
    have hd4_ne : d4 ≠ 0 := fun h => by rw [h, abs_zero] at hd4_ge; linarith
    have hcl := divDiff4_clear_denom (p0 : ℝ) (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ)
      (q0 : ℝ) (q1 : ℝ) (q2 : ℝ) (q3 : ℝ) (q4 : ℝ) hd0_ne hd1_ne hd2_ne hd3_ne hd4_ne
    have hDc : (D : ℝ) =
        (q0 : ℝ) * (((p2 : ℝ) - (p1 : ℝ)) * ((p3 : ℝ) - (p1 : ℝ)) * ((p4 : ℝ) - (p1 : ℝ)) *
          ((p3 : ℝ) - (p2 : ℝ)) * ((p4 : ℝ) - (p2 : ℝ)) * ((p4 : ℝ) - (p3 : ℝ))) -
        (q1 : ℝ) * (((p2 : ℝ) - (p0 : ℝ)) * ((p3 : ℝ) - (p0 : ℝ)) * ((p4 : ℝ) - (p0 : ℝ)) *
          ((p3 : ℝ) - (p2 : ℝ)) * ((p4 : ℝ) - (p2 : ℝ)) * ((p4 : ℝ) - (p3 : ℝ))) +
        (q2 : ℝ) * (((p1 : ℝ) - (p0 : ℝ)) * ((p3 : ℝ) - (p0 : ℝ)) * ((p4 : ℝ) - (p0 : ℝ)) *
          ((p3 : ℝ) - (p1 : ℝ)) * ((p4 : ℝ) - (p1 : ℝ)) * ((p4 : ℝ) - (p3 : ℝ))) -
        (q3 : ℝ) * (((p1 : ℝ) - (p0 : ℝ)) * ((p2 : ℝ) - (p0 : ℝ)) * ((p4 : ℝ) - (p0 : ℝ)) *
          ((p2 : ℝ) - (p1 : ℝ)) * ((p4 : ℝ) - (p1 : ℝ)) * ((p4 : ℝ) - (p2 : ℝ))) +
        (q4 : ℝ) * (((p1 : ℝ) - (p0 : ℝ)) * ((p2 : ℝ) - (p0 : ℝ)) * ((p3 : ℝ) - (p0 : ℝ)) *
          ((p2 : ℝ) - (p1 : ℝ)) * ((p3 : ℝ) - (p1 : ℝ)) * ((p3 : ℝ) - (p2 : ℝ))) := by
      simp only [D, a01, a02, a03, a04, a12, a13, a14, a23, a24, a34,
        Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    have hWc : (W : ℝ) =
        ((p1 : ℝ) - (p0 : ℝ)) * ((p2 : ℝ) - (p0 : ℝ)) * ((p3 : ℝ) - (p0 : ℝ)) *
        ((p4 : ℝ) - (p0 : ℝ)) * ((p2 : ℝ) - (p1 : ℝ)) * ((p3 : ℝ) - (p1 : ℝ)) *
        ((p4 : ℝ) - (p1 : ℝ)) * ((p3 : ℝ) - (p2 : ℝ)) * ((p4 : ℝ) - (p2 : ℝ)) *
        ((p4 : ℝ) - (p3 : ℝ)) := by
      simp only [W, a01, a02, a03, a04, a12, a13, a14, a23, a24, a34,
        Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [hDc, hcl, ← hWc]
  have hD_pos : (0 : ℝ) < (D : ℝ) := by rw [hD_eq]; exact mul_pos hW_pos hQdd_pos
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by
    have hDz : 0 < D := by exact_mod_cast hD_pos
    have hDz1 : 1 ≤ D := by omega
    exact_mod_cast hDz1
  have hW_le : (W : ℝ) ≤ ((p4 - p0 : ℕ) : ℝ) ^ 10 := by
    have hW_z : W ≤ ((p4 - p0 : ℕ) : ℤ) ^ 10 := by
      set Lz : ℤ := ((p4 - p0 : ℕ) : ℤ)
      have nL : 0 ≤ Lz := by omega
      have hmul2 : ∀ x y : ℤ, 0 ≤ x → x ≤ Lz → 0 ≤ y → y ≤ Lz → x * y ≤ Lz * Lz :=
        fun x y _ hx hy0 hy => mul_le_mul hx hy hy0 nL
      have b1 : a01 * a02 ≤ Lz * Lz := hmul2 a01 a02 (by omega) (by omega) (by omega) (by omega)
      have b2 : a03 * a04 ≤ Lz * Lz := hmul2 a03 a04 (by omega) (by omega) (by omega) (by omega)
      have b3 : a12 * a13 ≤ Lz * Lz := hmul2 a12 a13 (by omega) (by omega) (by omega) (by omega)
      have b4 : a14 * a23 ≤ Lz * Lz := hmul2 a14 a23 (by omega) (by omega) (by omega) (by omega)
      have b5 : a24 * a34 ≤ Lz * Lz := hmul2 a24 a34 (by omega) (by omega) (by omega) (by omega)
      have nn1 : 0 ≤ a01 * a02 := mul_nonneg (by omega) (by omega)
      have nn2 : 0 ≤ a03 * a04 := mul_nonneg (by omega) (by omega)
      have nn3 : 0 ≤ a12 * a13 := mul_nonneg (by omega) (by omega)
      have nn4 : 0 ≤ a14 * a23 := mul_nonneg (by omega) (by omega)
      have nn5 : 0 ≤ a24 * a34 := mul_nonneg (by omega) (by omega)
      have L2 : 0 ≤ Lz * Lz := mul_nonneg nL nL
      have p12 : (a01 * a02) * (a03 * a04) ≤ (Lz * Lz) * (Lz * Lz) := mul_le_mul b1 b2 nn2 L2
      have p34 : (a12 * a13) * (a14 * a23) ≤ (Lz * Lz) * (Lz * Lz) := mul_le_mul b3 b4 nn4 L2
      have p14 : ((a01 * a02) * (a03 * a04)) * ((a12 * a13) * (a14 * a23)) ≤
          ((Lz * Lz) * (Lz * Lz)) * ((Lz * Lz) * (Lz * Lz)) :=
        mul_le_mul p12 p34 (mul_nonneg nn3 nn4) (mul_nonneg L2 L2)
      have p15 : (((a01 * a02) * (a03 * a04)) * ((a12 * a13) * (a14 * a23))) * (a24 * a34) ≤
          (((Lz * Lz) * (Lz * Lz)) * ((Lz * Lz) * (Lz * Lz))) * (Lz * Lz) :=
        mul_le_mul p14 b5 nn5 (mul_nonneg (mul_nonneg L2 L2) (mul_nonneg L2 L2))
      have hW_rw : W = (((a01 * a02) * (a03 * a04)) * ((a12 * a13) * (a14 * a23))) * (a24 * a34) := by
        dsimp only [W]; ring
      have hL_rw : Lz ^ 10 = (((Lz * Lz) * (Lz * Lz)) * ((Lz * Lz) * (Lz * Lz))) * (Lz * Lz) := by
        ring
      rw [hW_rw, hL_rw]
      exact p15
    exact_mod_cast hW_z
  have h1_le : (1 : ℝ) ≤ ((p4 - p0 : ℕ) : ℝ) ^ 10 * (10 * (m : ℝ) / (P : ℝ) ^ 6) := by
    have hle1 : (W : ℝ) * Qdd ≤ (W : ℝ) * (10 * (m : ℝ) / (P : ℝ) ^ 6) :=
      mul_le_mul_of_nonneg_left hQdd_hi hW_pos.le
    have hle2 : (W : ℝ) * (10 * (m : ℝ) / (P : ℝ) ^ 6) ≤
        ((p4 - p0 : ℕ) : ℝ) ^ 10 * (10 * (m : ℝ) / (P : ℝ) ^ 6) :=
      mul_le_mul_of_nonneg_right hW_le (by positivity)
    linarith
  have hrew : ((p4 - p0 : ℕ) : ℝ) ^ 10 * (10 * (m : ℝ) / (P : ℝ) ^ 6) =
      10 * (m : ℝ) * ((p4 - p0 : ℕ) : ℝ) ^ 10 / (P : ℝ) ^ 6 := by ring
  rw [hrew, le_div_iff₀ (pow_pos hP_pos 6)] at h1_le
  linarith

private lemma strictMono_nat_add_le {n : ℕ} (e : Fin n ↪o ℕ) :
    ∀ k i : ℕ, (hi : i + k < n) → e ⟨i, by omega⟩ + k ≤ e ⟨i + k, hi⟩ := by
  intro k
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hi
    have hprev := ih i (by omega)
    have hlt : e ⟨i + k, by omega⟩ < e ⟨i + (k + 1), hi⟩ := by
      apply e.strictMono
      simp [Fin.lt_def]
    omega

private lemma dyadic_p_card_le {m h P s : ℕ} (A : Finset ℕ)
    (hm : 1 ≤ m) (hP : 1 ≤ P) (hs : 1 ≤ s)
    (hstep : 64 * h * P ^ 4 < m * s ^ 4)
    (hA : ∀ p ∈ A, P ≤ p ∧ p ≤ 2 * P ∧ ∃ q : ℕ, m ≤ q * p ^ 2 ∧ q * p ^ 2 ≤ m + h) :
    (A.card : ℝ) ≤ 4 * (s : ℝ) +
      4 * (s : ℝ) * ((10 * (m : ℝ)) ^ ((1 : ℝ) / 10) * (P : ℝ) ^ ((2 : ℝ) / 5)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  by_cases hcard0 : A.card = 0
  · rw [hcard0, Nat.cast_zero]
    positivity
  · set N := A.card
    have hN_pos : 0 < N := Nat.pos_of_ne_zero hcard0
    let e : Fin N ↪o ℕ := A.orderEmbOfFin rfl
    set Δ : ℝ := ((P : ℝ) ^ 6 / (10 * (m : ℝ))) ^ ((1 : ℝ) / 10)
    have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos (by positivity) _
    have hstep_gap : ∀ i : ℕ, (hi : i + 4 * s < N) →
        Δ ≤ (e ⟨i + 4 * s, hi⟩ : ℝ) - (e ⟨i, by omega⟩ : ℝ) := by
      intro i hi
      set p0 := e ⟨i, by omega⟩
      set p1 := e ⟨i + s, by omega⟩
      set p2 := e ⟨i + 2 * s, by omega⟩
      set p3 := e ⟨i + 3 * s, by omega⟩
      set p4 := e ⟨i + 4 * s, hi⟩
      have h01 : p0 + s ≤ p1 := strictMono_nat_add_le e s i (by omega)
      have h12 : p1 + s ≤ p2 := by
        have h1 := strictMono_nat_add_le e s (i + s) (by omega)
        have hidx : (⟨i + s + s, by omega⟩ : Fin N) = ⟨i + 2 * s, by omega⟩ := by
          ext; simp; omega
        rw [hidx] at h1; exact h1
      have h23 : p2 + s ≤ p3 := by
        have h1 := strictMono_nat_add_le e s (i + 2 * s) (by omega)
        have hidx : (⟨i + 2 * s + s, by omega⟩ : Fin N) = ⟨i + 3 * s, by omega⟩ := by
          ext; simp; omega
        rw [hidx] at h1; exact h1
      have h34 : p3 + s ≤ p4 := by
        have h1 := strictMono_nat_add_le e s (i + 3 * s) (by omega)
        have hidx : (⟨i + 3 * s + s, by omega⟩ : Fin N) = ⟨i + 4 * s, hi⟩ := by
          ext; simp; omega
        rw [hidx] at h1; exact h1
      rcases hA p0 (A.orderEmbOfFin_mem rfl ⟨i, by omega⟩) with ⟨hP0, _, q0, hq0a, hq0b⟩
      rcases hA p1 (A.orderEmbOfFin_mem rfl ⟨i + s, by omega⟩) with ⟨_, _, q1, hq1a, hq1b⟩
      rcases hA p2 (A.orderEmbOfFin_mem rfl ⟨i + 2 * s, by omega⟩) with ⟨_, _, q2, hq2a, hq2b⟩
      rcases hA p3 (A.orderEmbOfFin_mem rfl ⟨i + 3 * s, by omega⟩) with ⟨_, _, q3, hq3a, hq3b⟩
      rcases hA p4 (A.orderEmbOfFin_mem rfl ⟨i + 4 * s, hi⟩) with ⟨_, h4P, q4, hq4a, hq4b⟩
      have hgap := fourth_diff_p_gap hm hP hs hstep hP0 h01 h12 h23 h34 h4P
        hq0a hq0b hq1a hq1b hq2a hq2b hq3a hq3b hq4a hq4b
      have hdiv : (P : ℝ) ^ 6 / (10 * (m : ℝ)) ≤ ((p4 - p0 : ℕ) : ℝ) ^ 10 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 10)
      have hrhs : (((p4 - p0 : ℕ) : ℝ) ^ 10) ^ ((1 : ℝ) / 10) = ((p4 - p0 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      rw [hrhs] at hpow
      have hsub : ((p4 - p0 : ℕ) : ℝ) = (p4 : ℝ) - (p0 : ℝ) :=
        Nat.cast_sub (by omega : p0 ≤ p4)
      linarith
    have hind : ∀ r : ℕ, (hr : 4 * s * r < N) →
        (e ⟨0, hN_pos⟩ : ℝ) + (r : ℝ) * Δ ≤ (e ⟨4 * s * r, hr⟩ : ℝ) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hmul_eq : 4 * s * (r + 1) = 4 * s * r + 4 * s := by ring
        have hprev := ih (by omega)
        have hst := hstep_gap (4 * s * r) (by omega)
        have hidx : (⟨4 * s * r + 4 * s, by omega⟩ : Fin N) = ⟨4 * s * (r + 1), hr⟩ := by
          ext; simp; ring
        rw [hidx] at hst
        push_cast
        linarith
    set t := (N - 1) / (4 * s)
    have ht_lt : 4 * s * t < N := by
      have hmul : 4 * s * t ≤ N - 1 := Nat.mul_div_le (N - 1) (4 * s)
      omega
    have htele := hind t ht_lt
    have he0_ge : (P : ℝ) ≤ (e ⟨0, hN_pos⟩ : ℝ) := by
      exact_mod_cast (hA _ (A.orderEmbOfFin_mem rfl ⟨0, hN_pos⟩)).1
    have het_le : (e ⟨4 * s * t, ht_lt⟩ : ℝ) ≤ 2 * (P : ℝ) := by
      exact_mod_cast (hA _ (A.orderEmbOfFin_mem rfl ⟨4 * s * t, ht_lt⟩)).2.1
    have htΔ_le : (t : ℝ) * Δ ≤ (P : ℝ) := by linarith
    have ht_le : (t : ℝ) ≤ (10 * (m : ℝ)) ^ ((1 : ℝ) / 10) * (P : ℝ) ^ ((2 : ℝ) / 5) := by
      have h1 : (t : ℝ) ≤ (P : ℝ) / Δ := (le_div_iff₀ hΔ_pos).mpr htΔ_le
      have hrew : (P : ℝ) / Δ = (10 * (m : ℝ)) ^ ((1 : ℝ) / 10) * (P : ℝ) ^ ((2 : ℝ) / 5) := by
        dsimp only [Δ]
        rw [Real.div_rpow (by positivity) (by positivity), div_div_eq_mul_div,
          ← Real.rpow_natCast (P : ℝ) 6, ← Real.rpow_mul hP_pos.le]
        have h35 : ((6 : ℕ) : ℝ) * ((1 : ℝ) / 10) = (3 : ℝ) / 5 := by norm_num
        rw [h35, div_eq_iff (Real.rpow_pos_of_pos hP_pos _).ne']
        calc
          (P : ℝ) * (10 * (m : ℝ)) ^ ((1 : ℝ) / 10)
              = (P : ℝ) ^ ((2 : ℝ) / 5 + (3 : ℝ) / 5) * (10 * (m : ℝ)) ^ ((1 : ℝ) / 10) := by
                norm_num
          _ = (P : ℝ) ^ ((2 : ℝ) / 5) * (P : ℝ) ^ ((3 : ℝ) / 5) *
                (10 * (m : ℝ)) ^ ((1 : ℝ) / 10) := by rw [Real.rpow_add hP_pos]
          _ = (10 * (m : ℝ)) ^ ((1 : ℝ) / 10) * (P : ℝ) ^ ((2 : ℝ) / 5) *
                (P : ℝ) ^ ((3 : ℝ) / 5) := by ring
      linarith
    have hN_le : N ≤ 4 * s + 4 * s * t := by
      have hdiv : N - 1 < 4 * s * (t + 1) := Nat.lt_mul_div_succ (N - 1) (by positivity)
      have hmul_eq : 4 * s * (t + 1) = 4 * s * t + 4 * s := by ring
      omega
    have hN_r : (N : ℝ) ≤ 4 * (s : ℝ) + 4 * (s : ℝ) * (t : ℝ) := by exact_mod_cast hN_le
    have hmul_t := mul_le_mul_of_nonneg_left ht_le (by positivity : (0 : ℝ) ≤ 4 * (s : ℝ))
    linarith

private lemma h1_proof : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1.H1 := by
  have hlog_lim : Tendsto
      (fun m : ℕ => 180 * (Real.log (m : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 500)))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 500))
        atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 500)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    simpa using hbase.const_mul 180
  refine squeeze_zero' ?_ ?_ hlog_lim
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    positivity
  · filter_upwards [eventually_ge_atTop (32 : ℕ)] with m hm
    classical
    set M : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
    set L : ℝ := Real.log (m : ℝ)
    set h : ℕ := ⌊M⌋₊
    set S := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
        2 * M * Real.sqrt L < (p : ℝ) ∧ (p : ℝ) ≤ (m : ℝ) ^ ((21 : ℝ) / (100 : ℝ))}
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hM_pos : 0 < M := Real.rpow_pos_of_pos hm_pos _
    have hh_le_M : (h : ℝ) ≤ M := Nat.floor_le hM_pos.le
    have hL_gt1 : 1 < L := by
      have he : Real.exp 1 < (m : ℝ) := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
        linarith
      have hlog := Real.log_lt_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at hlog
    have hsqrtL_ge1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL_gt1.le
    have hM_ge2 : 2 ≤ M := by
      dsimp only [M]
      have h32 : ((32 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hpow := Real.rpow_le_rpow (by norm_num) h32 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 5)
      have h32_5 : ((32 : ℕ) : ℝ) ^ ((1 : ℝ) / 5) = 2 := by
        rw [show ((32 : ℕ) : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    set A : Finset ℕ :=
      (Finset.Icc 1 m).filter fun p =>
        (p : ℝ) ≤ (m : ℝ) ^ ((21 : ℝ) / (100 : ℝ)) ∧
        ∃ q : ℕ, m ≤ q * p ^ 2 ∧ q * p ^ 2 ≤ m + h
    have hS_le_A : S.ncard ≤ A.card := by
      let f : ℕ → ℕ := fun n => if hn : n ∈ S then Classical.choose hn.2.2 else 0
      have hmaps : Set.MapsTo f S (A : Set ℕ) := by
        intro n hn
        have hf : f n = Classical.choose hn.2.2 := dif_pos hn
        set p := Classical.choose hn.2.2
        have hspec := Classical.choose_spec hn.2.2
        rw [hf]
        show p ∈ A
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hp_pos : 1 ≤ p := hspec.1.pos
        have hp_le_m : p ≤ m := by
          have h1 : (m : ℝ) ^ ((21 : ℝ) / 100) ≤ (m : ℝ) := by
            calc
              (m : ℝ) ^ ((21 : ℝ) / 100) ≤ (m : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
              _ = (m : ℝ) := Real.rpow_one _
          have : (p : ℝ) ≤ (m : ℝ) := hspec.2.2.2.trans h1
          exact_mod_cast this
        have hmul_eq : (n / p ^ 2) * p ^ 2 = n := by
          rw [mul_comm]
          exact Nat.mul_div_cancel' hspec.2.1
        have hlo : m ≤ (n / p ^ 2) * p ^ 2 := by rw [hmul_eq]; exact hn.1
        have hhi : (n / p ^ 2) * p ^ 2 ≤ m + h := by rw [hmul_eq]; exact hn.2.1
        exact ⟨⟨hp_pos, hp_le_m⟩, hspec.2.2.2, n / p ^ 2, hlo, hhi⟩
      have hinj : Set.InjOn f S := by
        intro n1 hn1 n2 hn2 heq
        have hf1 : f n1 = Classical.choose hn1.2.2 := dif_pos hn1
        have hf2 : f n2 = Classical.choose hn2.2.2 := dif_pos hn2
        set p := Classical.choose hn1.2.2
        have hs1 := Classical.choose_spec hn1.2.2
        have hs2 := Classical.choose_spec hn2.2.2
        have hp_eq : Classical.choose hn2.2.2 = p := by rw [← hf2, ← heq, hf1]
        have hdvd1 : p ^ 2 ∣ n1 := hs1.2.1
        have hdvd2 : p ^ 2 ∣ n2 := hp_eq ▸ hs2.2.1
        have hp2_gt_h : h < p ^ 2 := by
          have h1 : M < (p : ℝ) := by
            have : M * 1 ≤ M * Real.sqrt L := mul_le_mul_of_nonneg_left hsqrtL_ge1 hM_pos.le
            linarith [hs1.2.2.1]
          have h2 : M < (p : ℝ) ^ 2 := by
            have : (p : ℝ) * 1 < (p : ℝ) * (p : ℝ) := by nlinarith
            linarith [show (p : ℝ) * (p : ℝ) = (p : ℝ) ^ 2 by ring]
          have : (h : ℝ) < (p : ℝ) ^ 2 := lt_of_le_of_lt hh_le_M h2
          exact_mod_cast this
        rcases le_total n1 n2 with hle | hle
        · have hsub_dvd : p ^ 2 ∣ n2 - n1 := Nat.dvd_sub hdvd2 hdvd1
          have hsub_lt : n2 - n1 < p ^ 2 := by
            have h1 := hn1.1; have h2 := hn2.2.1; omega
          have hzero : n2 - n1 = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd hsub_lt
          omega
        · have hsub_dvd : p ^ 2 ∣ n1 - n2 := Nat.dvd_sub hdvd1 hdvd2
          have hsub_lt : n1 - n2 < p ^ 2 := by
            have h1 := hn2.1; have h2 := hn1.2.1; omega
          have hzero : n1 - n2 = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd hsub_lt
          omega
      have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet A)
      rwa [Set.ncard_coe_finset] at hle
    set s : ℕ := ⌊4 * (m : ℝ) ^ ((1 : ℝ) / 100)⌋₊ + 1
    have hs_pos : 1 ≤ s := by omega
    have hs_gt : 4 * (m : ℝ) ^ ((1 : ℝ) / 100) < (s : ℝ) := by
      have := Nat.lt_floor_add_one (4 * (m : ℝ) ^ ((1 : ℝ) / 100))
      have hcast : (s : ℝ) = (⌊4 * (m : ℝ) ^ ((1 : ℝ) / 100)⌋₊ : ℝ) + 1 := by push_cast [s]; ring
      linarith
    have hs_le : (s : ℝ) ≤ 5 * (m : ℝ) ^ ((1 : ℝ) / 100) := by
      have hfl : (⌊4 * (m : ℝ) ^ ((1 : ℝ) / 100)⌋₊ : ℝ) ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / 100) :=
        Nat.floor_le (by positivity)
      have hm100_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 100) :=
        Real.one_le_rpow hm1 (by norm_num)
      have hcast : (s : ℝ) = (⌊4 * (m : ℝ) ^ ((1 : ℝ) / 100)⌋₊ : ℝ) + 1 := by push_cast [s]; ring
      linarith
    set J : ℕ := Nat.log 2 m + 1
    let blk : ℕ → Finset ℕ := fun j =>
      A.filter fun p => 2 ^ j ≤ p ∧ p ≤ 2 * 2 ^ j
    have hA_sub : A ⊆ (Finset.range J).biUnion blk := by
      intro p hp
      rw [Finset.mem_biUnion]
      have hp_Icc := (Finset.mem_filter.mp hp).1
      have hp_pos : 1 ≤ p := (Finset.mem_Icc.mp hp_Icc).1
      have hp_hi : p ≤ m := (Finset.mem_Icc.mp hp_Icc).2
      set j := Nat.log 2 p
      have hj_lo : 2 ^ j ≤ p := Nat.pow_log_le_self 2 (by omega)
      have hj_hi : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
      have hj_lt : j < J := by
        have hmono : Nat.log 2 p ≤ Nat.log 2 m := Nat.log_mono_right hp_hi
        omega
      refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
      rw [Finset.mem_filter]
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      exact ⟨hp, hj_lo, by omega⟩
    have hA_card_le : A.card ≤ ∑ j ∈ Finset.range J, (blk j).card :=
      (Finset.card_le_card hA_sub).trans Finset.card_biUnion_le
    have hblk_bound : ∀ j ∈ Finset.range J,
        ((blk j).card : ℝ) ≤ 60 * (m : ℝ) ^ ((97 : ℝ) / 500) := by
      intro j _
      by_cases hne : (blk j).Nonempty
      · set Pj : ℕ := 2 ^ j
        have hPj_pos : 1 ≤ Pj := Nat.one_le_pow j 2 (by norm_num)
        have hPj_le : (Pj : ℝ) ≤ (m : ℝ) ^ ((21 : ℝ) / 100) := by
          rcases hne with ⟨p0, hp0⟩
          have h1 := Finset.mem_filter.mp hp0
          have h2 := Finset.mem_filter.mp h1.1
          exact le_trans (by exact_mod_cast h1.2.1) h2.2.1
        have hstep_j : 64 * h * Pj ^ 4 < m * s ^ 4 := by
          have hPj4 : (Pj : ℝ) ^ 4 ≤ (m : ℝ) ^ ((84 : ℝ) / 100) := by
            have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Pj) hPj_le 4
            have h2 : ((m : ℝ) ^ ((21 : ℝ) / 100)) ^ 4 = (m : ℝ) ^ ((84 : ℝ) / 100) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
              norm_num
            linarith
          have hlhs : 64 * (h : ℝ) * (Pj : ℝ) ^ 4 ≤ 64 * (m : ℝ) ^ ((104 : ℝ) / 100) := by
            have h1 := mul_le_mul hh_le_M hPj4 (by positivity) hM_pos.le
            have h2 : M * (m : ℝ) ^ ((84 : ℝ) / 100) = (m : ℝ) ^ ((104 : ℝ) / 100) := by
              dsimp only [M]
              rw [← Real.rpow_add hm_pos]
              norm_num
            linarith
          have hs4 : 256 * (m : ℝ) ^ ((4 : ℝ) / 100) < (s : ℝ) ^ 4 := by
            have h1 := pow_lt_pow_left₀ hs_gt (by positivity) (by norm_num : 4 ≠ 0)
            have h2 : (4 * (m : ℝ) ^ ((1 : ℝ) / 100)) ^ 4 = 256 * (m : ℝ) ^ ((4 : ℝ) / 100) := by
              rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / 100)) 4, ← Real.rpow_mul hm_pos.le]
              norm_num
            linarith
          have hrhs : 256 * (m : ℝ) ^ ((104 : ℝ) / 100) < (m : ℝ) * (s : ℝ) ^ 4 := by
            have h1 := mul_lt_mul_of_pos_left hs4 hm_pos
            have h2 : (m : ℝ) * (256 * (m : ℝ) ^ ((4 : ℝ) / 100)) =
                256 * (m : ℝ) ^ ((104 : ℝ) / 100) := by
              calc
                (m : ℝ) * (256 * (m : ℝ) ^ ((4 : ℝ) / 100))
                    = 256 * ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 100)) := by
                      rw [Real.rpow_one]; ring
                _ = 256 * (m : ℝ) ^ ((104 : ℝ) / 100) := by rw [← Real.rpow_add hm_pos]; norm_num
            linarith
          have hpos104 : 0 < (m : ℝ) ^ ((104 : ℝ) / 100) := by positivity
          have hfinal_r : (64 * (h : ℝ) * (Pj : ℝ) ^ 4) < (m : ℝ) * (s : ℝ) ^ 4 := by linarith
          exact_mod_cast hfinal_r
        have hdy := dyadic_p_card_le (blk j) (by omega) hPj_pos hs_pos hstep_j (by
          intro p hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Finset.mem_filter.mp h1.1
          exact ⟨h1.2.1, h1.2.2, h2.2.2⟩)
        have h10_le : (10 : ℝ) ^ ((1 : ℝ) / 10) ≤ 2 := by
          have hpow : ((10 : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) ≤ (2 : ℝ) ^ (10 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
            norm_num
          by_contra hgt
          push Not at hgt
          have hlt := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : 10 ≠ 0)
          linarith
        have hPj_25 : (Pj : ℝ) ^ ((2 : ℝ) / 5) ≤ (m : ℝ) ^ ((84 : ℝ) / 1000) := by
          have h1 := Real.rpow_le_rpow (Nat.cast_nonneg Pj) hPj_le (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 5)
          have h2 : ((m : ℝ) ^ ((21 : ℝ) / 100)) ^ ((2 : ℝ) / 5) = (m : ℝ) ^ ((84 : ℝ) / 1000) := by
            rw [← Real.rpow_mul hm_pos.le]
            norm_num
          linarith
        have hterm : (10 * (m : ℝ)) ^ ((1 : ℝ) / 10) * (Pj : ℝ) ^ ((2 : ℝ) / 5) ≤
            2 * (m : ℝ) ^ ((184 : ℝ) / 1000) := by
          rw [Real.mul_rpow (by norm_num) hm_pos.le]
          have h1 := mul_le_mul h10_le
            (mul_le_mul_of_nonneg_left hPj_25 (Real.rpow_nonneg hm_pos.le ((1 : ℝ) / 10)))
            (by positivity) (by norm_num)
          have h2 : (m : ℝ) ^ ((1 : ℝ) / 10) * (m : ℝ) ^ ((84 : ℝ) / 1000) =
              (m : ℝ) ^ ((184 : ℝ) / 1000) := by
            rw [← Real.rpow_add hm_pos]
            norm_num
          linarith
        have hprod : 4 * (s : ℝ) * ((10 * (m : ℝ)) ^ ((1 : ℝ) / 10) * (Pj : ℝ) ^ ((2 : ℝ) / 5)) ≤
            40 * (m : ℝ) ^ ((97 : ℝ) / 500) := by
          have h1 : 4 * (s : ℝ) ≤ 20 * (m : ℝ) ^ ((1 : ℝ) / 100) := by linarith
          have h2 := mul_le_mul h1 hterm (by positivity) (by positivity)
          have h3 : 20 * (m : ℝ) ^ ((1 : ℝ) / 100) * (2 * (m : ℝ) ^ ((184 : ℝ) / 1000)) =
              40 * (m : ℝ) ^ ((97 : ℝ) / 500) := by
            calc
              20 * (m : ℝ) ^ ((1 : ℝ) / 100) * (2 * (m : ℝ) ^ ((184 : ℝ) / 1000))
                  = 40 * ((m : ℝ) ^ ((1 : ℝ) / 100) * (m : ℝ) ^ ((184 : ℝ) / 1000)) := by ring
              _ = 40 * (m : ℝ) ^ ((97 : ℝ) / 500) := by rw [← Real.rpow_add hm_pos]; norm_num
          linarith
        have h4s_le : 4 * (s : ℝ) ≤ 20 * (m : ℝ) ^ ((97 : ℝ) / 500) := by
          have hpow : (m : ℝ) ^ ((1 : ℝ) / 100) ≤ (m : ℝ) ^ ((97 : ℝ) / 500) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
          linarith
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty, Nat.cast_zero]
        positivity
    have hJ_le : (J : ℝ) ≤ 3 * L := by
      have hpow_le : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
      have hlog_le := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow] at hlog_le
      have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hnat_mul : (Nat.log 2 m : ℝ) * ((1 : ℝ) / 2) ≤ (Nat.log 2 m : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
      have hJ_cast : (J : ℝ) = (Nat.log 2 m : ℝ) + 1 := by push_cast [J]; ring
      linarith
    have hA_r : (A.card : ℝ) ≤ 180 * L * (m : ℝ) ^ ((97 : ℝ) / 500) := by
      have h1 : (A.card : ℝ) ≤ ∑ j ∈ Finset.range J, ((blk j).card : ℝ) := by
        exact_mod_cast hA_card_le
      have h2 := Finset.sum_le_sum hblk_bound
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right hJ_le
        (by positivity : (0 : ℝ) ≤ 60 * (m : ℝ) ^ ((97 : ℝ) / 500))
      linarith
    have hS_r : (S.ncard : ℝ) ≤ 180 * L * (m : ℝ) ^ ((97 : ℝ) / 500) :=
      le_trans (by exact_mod_cast hS_le_A) hA_r
    have hdiv := div_le_div_of_nonneg_right hS_r hM_pos.le
    have hrew : 180 * L * (m : ℝ) ^ ((97 : ℝ) / 500) / M =
        180 * (L / (m : ℝ) ^ ((3 : ℝ) / 500)) := by
      dsimp only [M]
      have hm500 : 0 < (m : ℝ) ^ ((3 : ℝ) / 500) := by positivity
      rw [div_eq_iff hM_pos.ne']
      have hmul : (m : ℝ) ^ ((97 : ℝ) / 500) * (m : ℝ) ^ ((3 : ℝ) / 500) =
          (m : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_add hm_pos]
        norm_num
      field_simp [hm500.ne']
      exact hmul
    linarith

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H1.h1_proof
