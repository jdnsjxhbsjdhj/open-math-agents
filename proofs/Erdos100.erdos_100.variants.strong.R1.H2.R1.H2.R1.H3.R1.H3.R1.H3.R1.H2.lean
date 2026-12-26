import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Diametral coordinate frame, parabolic lens bounds, and off-axis bulk lower bound for
Erdos100.erdos_100.variants.strong.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H2.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

open Erdos100
open scoped EuclideanGeometry

private lemma dist_sq_eq_coords (u v : ℝ²) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

open Erdos100
open scoped EuclideanGeometry
open OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  classical
  intro ε hε _ n _ A hcard _ u hu v hv huv_ne huv_diam hstrip
  set D : ℝ := dist u v
  have hD_pos : 0 < D := dist_pos.mpr huv_ne
  set px : ℝ² → ℝ := fun z =>
    ((z 0 - u 0) * (v 0 - u 0) + (z 1 - u 1) * (v 1 - u 1)) / D
  set py : ℝ² → ℝ := fun z =>
    ((z 0 - u 0) * (-(v 1 - u 1)) + (z 1 - u 1) * (v 0 - u 0)) / D
  have hD_sq : D ^ 2 = (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    rw [show D = dist u v from rfl, dist_sq_eq_coords u v]
    ring
  have hpythag_u : ∀ z : ℝ², px z ^ 2 + py z ^ 2 = dist u z ^ 2 := by
    intro z
    rw [dist_sq_eq_coords u z]
    have hnum : ((z 0 - u 0) * (v 0 - u 0) + (z 1 - u 1) * (v 1 - u 1)) ^ 2 +
        ((z 0 - u 0) * (-(v 1 - u 1)) + (z 1 - u 1) * (v 0 - u 0)) ^ 2 =
        ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * ((u 0 - z 0) ^ 2 + (u 1 - z 1) ^ 2) := by
      ring
    simp only [px, py]
    rw [div_pow, div_pow, ← add_div, hnum, ← hD_sq]
    field_simp [hD_pos.ne']
  have hpythag_v : ∀ z : ℝ², (D - px z) ^ 2 + py z ^ 2 = dist v z ^ 2 := by
    intro z
    rw [dist_sq_eq_coords v z]
    have hnum : (D ^ 2 - ((z 0 - u 0) * (v 0 - u 0) + (z 1 - u 1) * (v 1 - u 1))) ^ 2 +
        ((z 0 - u 0) * (-(v 1 - u 1)) + (z 1 - u 1) * (v 0 - u 0)) ^ 2 =
        D ^ 2 * ((v 0 - z 0) ^ 2 + (v 1 - z 1) ^ 2) := by
      rw [hD_sq]
      ring
    simp only [px, py]
    rw [show D - ((z 0 - u 0) * (v 0 - u 0) + (z 1 - u 1) * (v 1 - u 1)) / D =
        (D ^ 2 - ((z 0 - u 0) * (v 0 - u 0) + (z 1 - u 1) * (v 1 - u 1))) / D by
      field_simp [hD_pos.ne']]
    rw [div_pow, div_pow, ← add_div, hnum]
    field_simp [hD_pos.ne']
  refine ⟨?_, ?_⟩
  · intro z hz
    have hdu : dist u z ≤ D := by
      rw [show D = Metric.diam (A : Set ℝ²) from huv_diam]
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hu hz
    have hdv : dist v z ≤ D := by
      rw [show D = Metric.diam (A : Set ℝ²) from huv_diam]
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hv hz
    have hpu := hpythag_u z
    have hpv := hpythag_v z
    have hpx_sq : px z ^ 2 ≤ D ^ 2 := by
      nlinarith only [hpu, hdu, sq_nonneg (py z), dist_nonneg (x := u) (y := z)]
    have hq_sq : (D - px z) ^ 2 ≤ D ^ 2 := by
      nlinarith only [hpv, hdv, sq_nonneg (py z), dist_nonneg (x := v) (y := z)]
    have hpx_le : px z ≤ D := by nlinarith only [hpx_sq, hD_pos]
    have hpx_ge : 0 ≤ px z := by nlinarith only [hq_sq, hD_pos]
    have hpy_le1 : py z ^ 2 ≤ 2 * D * px z := by
      have hdv_sq : dist v z ^ 2 ≤ D ^ 2 := by
        nlinarith only [hdv, dist_nonneg (x := v) (y := z)]
      have hexp : (D - px z) ^ 2 = D ^ 2 - 2 * D * px z + px z ^ 2 := by ring
      linarith only [hpv, hdv_sq, hexp, sq_nonneg (px z)]
    have hpy_le2 : py z ^ 2 ≤ 2 * D * (D - px z) := by
      have hdu_sq : dist u z ^ 2 ≤ D ^ 2 := by
        nlinarith only [hdu, dist_nonneg (x := u) (y := z)]
      have hexp : 2 * D * (D - px z) = 2 * D ^ 2 - 2 * D * px z := by ring
      have hsq_ge0 : (D - px z) ^ 2 ≥ 0 := sq_nonneg _
      have hexp2 : (D - px z) ^ 2 = D ^ 2 - 2 * D * px z + px z ^ 2 := by ring
      linarith only [hpu, hdu_sq, hexp, hsq_ge0, hexp2]
    have hpy_abs : |py z| ≤ Real.sqrt 3 / 2 * D := by
      have hpy_sq : py z ^ 2 ≤ (Real.sqrt 3 / 2 * D) ^ 2 := by
        have h3 : (Real.sqrt 3 / 2 * D) ^ 2 = 3 / 4 * D ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
          ring
        rw [h3]
        by_cases hmid : D / 2 ≤ px z
        · have hmid_sq : (D / 2) ^ 2 ≤ px z ^ 2 := by nlinarith only [hmid, hD_pos]
          nlinarith only [hpu, hdu, hmid_sq, dist_nonneg (x := u) (y := z)]
        · have hmid' : D / 2 ≤ D - px z := by linarith
          have hmid_sq : (D / 2) ^ 2 ≤ (D - px z) ^ 2 := by nlinarith only [hmid', hD_pos]
          nlinarith only [hpv, hdv, hmid_sq, dist_nonneg (x := v) (y := z)]
      have hr_nonneg : 0 ≤ Real.sqrt 3 / 2 * D := by positivity
      rw [← sq_abs] at hpy_sq
      nlinarith only [hpy_sq, hr_nonneg, abs_nonneg (py z)]
    exact ⟨hpx_ge, hpx_le, hpu, hpv, hpy_le1, hpy_le2, hpy_abs⟩
  · set e : ℝ² := !₂[-(v 1 - u 1) / D, (v 0 - u 0) / D]
    have he0 : e 0 = -(v 1 - u 1) / D := rfl
    have he1 : e 1 = (v 0 - u 0) / D := rfl
    have he : e 0 ^ 2 + e 1 ^ 2 = 1 := by
      rw [he0, he1, div_pow, div_pow, ← add_div]
      have hnum : (-(v 1 - u 1)) ^ 2 + (v 0 - u 0) ^ 2 = D ^ 2 := by
        rw [hD_sq]
        ring
      rw [hnum]
      field_simp [hD_pos.ne']
    set S := A.filter (fun z => |py z| ≤ (1 / 2) * Real.sqrt (ε / 3))
    set Aoff := A.filter (fun z => (1 / 2) * Real.sqrt (ε / 3) < |py z|)
    have hS_lt : (S.card : ℝ) < (1 - ε / 3) * (n : ℝ) + 1 := by
      by_contra hge
      push Not at hge
      obtain ⟨p, hp, q, hq, hgt⟩ := hstrip e he S (Finset.filter_subset _ _) hge
      have hp_le : |py p| ≤ (1 / 2) * Real.sqrt (ε / 3) := (Finset.mem_filter.mp hp).2
      have hq_le : |py q| ≤ (1 / 2) * Real.sqrt (ε / 3) := (Finset.mem_filter.mp hq).2
      have hrew : (p 0 - q 0) * e 0 + (p 1 - q 1) * e 1 = py p - py q := by
        rw [he0, he1]
        simp only [py]
        ring
      rw [hrew] at hgt
      have htri : |py p - py q| ≤ |py p| + |py q| := abs_sub _ _
      linarith
    have hpart : S.card + Aoff.card = n := by
      have hdisj : Disjoint S Aoff := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have h1 := (Finset.mem_filter.mp hz1).2
        have h2 := (Finset.mem_filter.mp hz2).2
        linarith
      have hunion : S ∪ Aoff = A := by
        ext z
        simp only [Finset.mem_union, Finset.mem_filter, S, Aoff]
        constructor
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        · intro hz
          rcases le_or_gt |py z| ((1 / 2) * Real.sqrt (ε / 3)) with hle | hgt
          · exact Or.inl ⟨hz, hle⟩
          · exact Or.inr ⟨hz, hgt⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
    have hpart_real : (S.card : ℝ) + (Aoff.card : ℝ) = (n : ℝ) := by exact_mod_cast hpart
    linarith
