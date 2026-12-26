import OMAStatements.S_mo_187826
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_187826

lemma two_zero (n : ℕ) : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := CharTwo.two_eq_zero

lemma sq_X (n : ℕ) (i : Fin n) : totalSq n (X i) = X i + X i ^ 2 := by
  simp [totalSq]

lemma hp {n m : ℕ} (d : ℕ) {P : MvPolynomial (Fin n) (ZMod 2)} (h : P.IsHomogeneous m) :
    homogeneousComponent d P = if m = d then P else 0 := by
  have h' := homogeneousComponent_of_mem (m := d) ((mem_homogeneousSubmodule m P).2 h)
  rw [h']
  simp only [eq_comm]

end OMA_Helpers

open MvPolynomial OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_187826.main := by
  intro n i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x0 x1 c1 c2
    have h0 : x0.IsHomogeneous 1 := isHomogeneous_X _ _
    have h1 : x1.IsHomogeneous 1 := isHomogeneous_X _ _
    have hc1 : c1.IsHomogeneous 1 := h0.add h1
    have hc2 : c2.IsHomogeneous 2 := h0.mul h1
    have h12 : (c1 * c2).IsHomogeneous 3 := hc1.mul hc2
    have h22 : (c2 ^ 2).IsHomogeneous 4 := hc2.pow 2
    have e2 : OMA.S_mo_187826.totalSq 2 c2 = c2 + c1 * c2 + c2 ^ 2 := by
      simp only [c1, c2, x0, x1, map_mul, sq_X]
      ring
    have e3 : OMA.S_mo_187826.homPart 3 (OMA.S_mo_187826.totalSq 2 c2) = c1 * c2 := by
      rw [e2, OMA.S_mo_187826.homPart, map_add, map_add, hp 3 hc2, hp 3 h12, hp 3 h22]
      simp
    refine ⟨?_, e2, ?_, e3, ?_, ?_⟩
    · simp only [c1, x0, x1, map_add, sq_X]
      linear_combination (-(X 0 * X 1)) * two_zero 2
    · rw [e2, OMA.S_mo_187826.homPart, map_add, map_add, hp 2 hc2, hp 2 h12, hp 2 h22]
      simp
    · rw [e2, OMA.S_mo_187826.homPart, map_add, map_add, hp 4 hc2, hp 4 h12, hp 4 h22]
      simp
    · rw [e3]
      linear_combination (c1 * c2) * two_zero 2
  · intro y0 y1 y2 d1 d2 d3
    have h0 : y0.IsHomogeneous 1 := isHomogeneous_X _ _
    have h1 : y1.IsHomogeneous 1 := isHomogeneous_X _ _
    have h2 : y2.IsHomogeneous 1 := isHomogeneous_X _ _
    have hd1 : d1.IsHomogeneous 1 := (h0.add h1).add h2
    have hd2 : d2.IsHomogeneous 2 := ((h0.mul h1).add (h1.mul h2)).add (h2.mul h0)
    have hd3 : d3.IsHomogeneous 3 := (h0.mul h1).mul h2
    have h12 : (d1 * d2 + d3).IsHomogeneous 3 := (hd1.mul hd2).add hd3
    have h22 : (d2 ^ 2).IsHomogeneous 4 := hd2.pow 2
    have h13 : (d1 * d3).IsHomogeneous 4 := hd1.mul hd3
    have h23 : (d2 * d3).IsHomogeneous 5 := hd2.mul hd3
    have h33 : (d3 ^ 2).IsHomogeneous 6 := hd3.pow 2
    have e2 : OMA.S_mo_187826.totalSq 3 d2 = d2 + (d1 * d2 + d3) + d2 ^ 2 := by
      simp only [d1, d2, d3, y0, y1, y2, map_mul, map_add, sq_X]
      linear_combination (-(X 0 * X 1 * X 2) * (2 + X 0 + X 1 + X 2)) * two_zero 3
    have e3 : OMA.S_mo_187826.totalSq 3 d3 = d3 + d1 * d3 + d2 * d3 + d3 ^ 2 := by
      simp only [d1, d2, d3, y0, y1, y2, map_mul, sq_X]
      ring
    refine ⟨?_, e2, e3, ?_, ?_, ?_⟩
    · simp only [d1, y0, y1, y2, map_add, sq_X]
      linear_combination (-(X 0 * X 1 + X 1 * X 2 + X 2 * X 0)) * two_zero 3
    · rw [e2, OMA.S_mo_187826.homPart, map_add, map_add, hp 3 hd2, hp 3 h12, hp 3 h22]
      simp
    · rw [e3, OMA.S_mo_187826.homPart, map_add, map_add, map_add, hp 4 hd3, hp 4 h13,
        hp 4 h23, hp 4 h33]
      simp
    · rw [e3, OMA.S_mo_187826.homPart, map_add, map_add, map_add, hp 5 hd3, hp 5 h13,
        hp 5 h23, hp 5 h33]
      simp
  · rw [map_sum, CharTwo.sum_sq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => sq_X n j
  · rw [sq_X, map_add, map_pow, sq_X]
    linear_combination (X i ^ 2 + X i ^ 3) * two_zero n
