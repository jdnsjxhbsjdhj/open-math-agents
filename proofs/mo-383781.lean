import OMAStatements.S_mo_383781
import Mathlib

namespace OMA.P_mo_383781

open OMA.S_mo_383781

lemma cartanOfAdj_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    cartanOfAdj A i j = (if i = j then 2 else 0) - A i j := by
  rw [cartanOfAdj, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

lemma det_via_LU {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (L U : Matrix (Fin n) (Fin n) ℚ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0)
    (hU : ∀ i j : Fin n, j < i → U i j = 0)
    (hLU : ∀ i j : Fin n, (M i j : ℚ) = ∑ k : Fin n, L i k * U k j)
    (hLd : ∀ i, L i i = 1)
    (d : ℚ) (hUd : (∏ i : Fin n, U i i) = d) :
    (M.det : ℚ) = d := by
  have hd : ((M.det : ℤ) : ℚ) = (M.map (Int.castRingHom ℚ)).det :=
    (RingHom.map_det (Int.castRingHom ℚ) M)
  have hm : M.map (Int.castRingHom ℚ) = L * U := by
    ext i j; simp only [Matrix.map_apply, Matrix.mul_apply]; exact hLU i j
  have hLt : L.transpose.BlockTriangular id := fun i j hij => hL j i hij
  have hUb : U.BlockTriangular id := fun i j hij => hU i j hij
  have hLdet : L.det = 1 := by
    rw [← Matrix.det_transpose L, Matrix.det_of_upperTriangular hLt]
    exact Finset.prod_eq_one fun i _ => hLd i
  rw [hd, hm, Matrix.det_mul, hLdet, one_mul, Matrix.det_of_upperTriangular hUb, hUd]

lemma det_D4 : (del0 (cartanOfAdj adjD4)).det = 4 := by
  let L : Matrix (Fin 4) (Fin 4) ℚ :=
    ![![1, 0, 0, 0],
      ![0, 1, 0, 0],
      ![0, 0, 1, 0],
      ![-1/2, -1/2, -1/2, 1]]
  let U : Matrix (Fin 4) (Fin 4) ℚ :=
    ![![2, 0, 0, -1],
      ![0, 2, 0, -1],
      ![0, 0, 2, -1],
      ![0, 0, 0, 1/2]]
  have h : ((del0 (cartanOfAdj adjD4)).det : ℚ) = 4 :=
    det_via_LU _ L U
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | (exfalso; exact absurd hij (by decide)) | simp [L])
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | (exfalso; exact absurd hij (by decide)) | simp [U])
      (fun i j => by
        fin_cases i <;> fin_cases j <;>
          (simp [L, U, del0, cartanOfAdj_apply, adjD4, Fin.sum_univ_four,
            Matrix.submatrix_apply, Fin.isValue]; try norm_num))
      (fun i => by fin_cases i <;> simp [L])
      4 (by simp [U, Fin.prod_univ_four]; norm_num)
  exact_mod_cast h

lemma det_E6 : (del0 (cartanOfAdj adjE6)).det = 3 := by
  let L : Matrix (Fin 6) (Fin 6) ℚ :=
    ![![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0],
      ![-1/2, 0, 0, 1, 0, 0],
      ![0, -1/2, 0, 0, 1, 0],
      ![0, 0, -1/2, -2/3, -2/3, 1]]
  let U : Matrix (Fin 6) (Fin 6) ℚ :=
    ![![2, 0, 0, -1, 0, 0],
      ![0, 2, 0, 0, -1, 0],
      ![0, 0, 2, 0, 0, -1],
      ![0, 0, 0, 3/2, 0, -1],
      ![0, 0, 0, 0, 3/2, -1],
      ![0, 0, 0, 0, 0, 1/6]]
  have h : ((del0 (cartanOfAdj adjE6)).det : ℚ) = 3 :=
    det_via_LU _ L U
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | (exfalso; exact absurd hij (by decide)) | simp [L])
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | (exfalso; exact absurd hij (by decide)) | simp [U])
      (fun i j => by
        fin_cases i <;> fin_cases j <;>
          (simp [L, U, del0, cartanOfAdj_apply, adjE6, Fin.sum_univ_six,
            Matrix.submatrix_apply, Fin.isValue]; try norm_num))
      (fun i => by fin_cases i <;> simp [L])
      3 (by simp [U, Fin.prod_univ_six]; norm_num)
  exact_mod_cast h

lemma det_E7 : (del0 (cartanOfAdj adjE7)).det = 2 := by
  let L : Matrix (Fin 7) (Fin 7) ℚ :=
    ![![1, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0],
      ![-1/2, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0],
      ![0, -1/2, 0, 0, 1, 0, 0],
      ![0, 0, -2/3, 0, 0, 1, 0],
      ![0, 0, 0, -1/2, -2/3, -3/4, 1]]
  let U : Matrix (Fin 7) (Fin 7) ℚ :=
    ![![2, 0, -1, 0, 0, 0, 0],
      ![0, 2, 0, 0, -1, 0, 0],
      ![0, 0, 3/2, 0, 0, -1, 0],
      ![0, 0, 0, 2, 0, 0, -1],
      ![0, 0, 0, 0, 3/2, 0, -1],
      ![0, 0, 0, 0, 0, 4/3, -1],
      ![0, 0, 0, 0, 0, 0, 1/12]]
  have h : ((del0 (cartanOfAdj adjE7)).det : ℚ) = 2 :=
    det_via_LU _ L U
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | (exfalso; exact absurd hij (by decide)) | simp [L])
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | (exfalso; exact absurd hij (by decide)) | simp [U])
      (fun i j => by
        fin_cases i <;> fin_cases j <;>
          (simp [L, U, del0, cartanOfAdj_apply, adjE7, Fin.sum_univ_seven,
            Matrix.submatrix_apply, Fin.isValue]; try norm_num))
      (fun i => by fin_cases i <;> simp [L])
      2 (by simp [U, Fin.prod_univ_seven]; norm_num)
  exact_mod_cast h

lemma det_E8 : (del0 (cartanOfAdj adjE8)).det = 1 := by
  let L : Matrix (Fin 8) (Fin 8) ℚ :=
    ![![1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0],
      ![-1/2, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, -2/3, 0, 1, 0, 0, 0],
      ![0, 0, 0, -1/2, 0, 1, 0, 0],
      ![0, 0, 0, 0, -3/4, 0, 1, 0],
      ![0, -1/2, 0, 0, 0, -2/3, -4/5, 1]]
  let U : Matrix (Fin 8) (Fin 8) ℚ :=
    ![![2, 0, -1, 0, 0, 0, 0, 0],
      ![0, 2, 0, 0, 0, 0, 0, -1],
      ![0, 0, 3/2, 0, -1, 0, 0, 0],
      ![0, 0, 0, 2, 0, -1, 0, 0],
      ![0, 0, 0, 0, 4/3, 0, -1, 0],
      ![0, 0, 0, 0, 0, 3/2, 0, -1],
      ![0, 0, 0, 0, 0, 0, 5/4, -1],
      ![0, 0, 0, 0, 0, 0, 0, 1/30]]
  have h : ((del0 (cartanOfAdj adjE8)).det : ℚ) = 1 :=
    det_via_LU _ L U
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | (exfalso; exact absurd hij (by decide)) | simp [L])
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | (exfalso; exact absurd hij (by decide)) | simp [U])
      (fun i j => by
        have hM : del0 (cartanOfAdj adjE8) i j =
            if i = j then 2 else if
              (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
              (i.val = 2 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 2) ∨
              (i.val = 4 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 4) ∨
              (i.val = 6 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 6) ∨
              (i.val = 7 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 7) ∨
              (i.val = 5 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 5) ∨
              (i.val = 7 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 7) then -1 else 0 := by
          simp only [del0, Matrix.submatrix_apply, cartanOfAdj_apply, adjE8, Matrix.of_apply]
          revert i j; decide
        rw [hM]; fin_cases i <;> fin_cases j <;>
          (simp [L, U, Fin.sum_univ_eight, Fin.isValue]; try norm_num))
      (fun i => by fin_cases i <;> simp [L])
      1 (by simp [U, Fin.prod_univ_eight]; norm_num)
  exact_mod_cast h

lemma cartanE7_entry (i j : Fin 8) :
    ((cartanOfAdj adjE7 i j : ℤ) : ℚ) =
      (if i.val = j.val then (2 : ℚ) else 0) - ((adjE7 i j : ℤ) : ℚ) := by
  rw [cartanOfAdj_apply, show (if i = j then (2 : ℤ) else 0) = (if i.val = j.val then 2 else 0) by simp [Fin.ext_iff]]
  split_ifs <;> push_cast <;> rfl

lemma cartanE8_entry (i j : Fin 9) :
    ((cartanOfAdj adjE8 i j : ℤ) : ℚ) =
      (if i.val = j.val then (2 : ℚ) else 0) - ((adjE8 i j : ℤ) : ℚ) := by
  rw [cartanOfAdj_apply, show (if i = j then (2 : ℤ) else 0) = (if i.val = j.val then 2 else 0) by simp [Fin.ext_iff]]
  split_ifs <;> push_cast <;> rfl

lemma e7_psd_ker (v : Fin 8 → ℚ) :
    0 ≤ dotProduct v (((cartanOfAdj adjE7).map Int.cast).mulVec v) ∧
      (((cartanOfAdj adjE7).map Int.cast).mulVec v = 0 ↔ ∃ c : ℚ, ∀ i, v i = c * dimE7 i) := by
  have hv0 : (0 : Fin 8).val = 0 := rfl
  have hv1 : (1 : Fin 8).val = 1 := rfl
  have hv2 : (2 : Fin 8).val = 2 := rfl
  have hv3 : (3 : Fin 8).val = 3 := rfl
  have hv4 : (4 : Fin 8).val = 4 := rfl
  have hv5 : (5 : Fin 8).val = 5 := rfl
  have hv6 : (6 : Fin 8).val = 6 := rfl
  have hv7 : (7 : Fin 8).val = 7 := rfl
  have hrow0 : (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 0 = 2 * v 0 - v 2 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; simp_rw [Matrix.map_apply, cartanE7_entry]
    simp only [adjE7, Matrix.of_apply, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]; norm_num; ring
  have hrow1 : (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 1 = 2 * v 1 - v 3 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; simp_rw [Matrix.map_apply, cartanE7_entry]
    simp only [adjE7, Matrix.of_apply, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]; norm_num; ring
  have hrow2 : (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 2 = 2 * v 2 - v 0 - v 5 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; simp_rw [Matrix.map_apply, cartanE7_entry]
    simp only [adjE7, Matrix.of_apply, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]; norm_num; ring
  have hrow3 : (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 3 = 2 * v 3 - v 1 - v 6 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; simp_rw [Matrix.map_apply, cartanE7_entry]
    simp only [adjE7, Matrix.of_apply, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]; norm_num; ring
  have hrow4 : (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 4 = 2 * v 4 - v 7 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; simp_rw [Matrix.map_apply, cartanE7_entry]
    simp only [adjE7, Matrix.of_apply, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]; norm_num; ring
  have hrow5 : (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 5 = 2 * v 5 - v 2 - v 7 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; simp_rw [Matrix.map_apply, cartanE7_entry]
    simp only [adjE7, Matrix.of_apply, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]; norm_num; ring
  have hrow6 : (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 6 = 2 * v 6 - v 3 - v 7 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; simp_rw [Matrix.map_apply, cartanE7_entry]
    simp only [adjE7, Matrix.of_apply, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]; norm_num; ring
  have hrow7 : (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 7 = 2 * v 7 - v 4 - v 5 - v 6 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; simp_rw [Matrix.map_apply, cartanE7_entry]
    simp only [adjE7, Matrix.of_apply, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]; norm_num; ring
  have hd0 : (dimE7 0 : ℚ) = 1 := by exact_mod_cast (rfl : dimE7 0 = 1)
  have hd1 : (dimE7 1 : ℚ) = 1 := by exact_mod_cast (rfl : dimE7 1 = 1)
  have hd2 : (dimE7 2 : ℚ) = 2 := by exact_mod_cast (rfl : dimE7 2 = 2)
  have hd3 : (dimE7 3 : ℚ) = 2 := by exact_mod_cast (rfl : dimE7 3 = 2)
  have hd4 : (dimE7 4 : ℚ) = 2 := by exact_mod_cast (rfl : dimE7 4 = 2)
  have hd5 : (dimE7 5 : ℚ) = 3 := by exact_mod_cast (rfl : dimE7 5 = 3)
  have hd6 : (dimE7 6 : ℚ) = 3 := by exact_mod_cast (rfl : dimE7 6 = 3)
  have hd7 : (dimE7 7 : ℚ) = 4 := by exact_mod_cast (rfl : dimE7 7 = 4)
  have hq : dotProduct v (((cartanOfAdj adjE7).map Int.cast).mulVec v) =
      2 * (v 0 - v 2 / 2) ^ 2 + 2 * (v 1 - v 3 / 2) ^ 2 +
      (3 / 2 : ℚ) * (v 2 - 2 * v 5 / 3) ^ 2 + (3 / 2 : ℚ) * (v 3 - 2 * v 6 / 3) ^ 2 +
      2 * (v 4 - v 7 / 2) ^ 2 + (4 / 3 : ℚ) * (v 5 - 3 * v 7 / 4) ^ 2 +
      (4 / 3 : ℚ) * (v 6 - 3 * v 7 / 4) ^ 2 := by
    rw [dotProduct, Fin.sum_univ_eight, hrow0, hrow1, hrow2, hrow3, hrow4, hrow5, hrow6, hrow7]
    ring
  refine ⟨by rw [hq]; positivity, ?_⟩
  constructor
  · intro h0
    have hz : dotProduct v (((cartanOfAdj adjE7).map Int.cast).mulVec v) = 0 := by rw [h0, dotProduct_zero]
    rw [hq] at hz
    have hsq0 : ∀ x : ℚ, 0 ≤ x ^ 2 := sq_nonneg
    have hz5 : v 5 - 3 * v 7 / 4 = 0 := sq_eq_zero_iff.mp (by
      linarith [hsq0 (v 0 - v 2 / 2), hsq0 (v 1 - v 3 / 2), hsq0 (v 2 - 2 * v 5 / 3),
        hsq0 (v 3 - 2 * v 6 / 3), hsq0 (v 4 - v 7 / 2), hsq0 (v 5 - 3 * v 7 / 4), hsq0 (v 6 - 3 * v 7 / 4)])
    have hz6 : v 6 - 3 * v 7 / 4 = 0 := sq_eq_zero_iff.mp (by
      linarith [hsq0 (v 0 - v 2 / 2), hsq0 (v 1 - v 3 / 2), hsq0 (v 2 - 2 * v 5 / 3),
        hsq0 (v 3 - 2 * v 6 / 3), hsq0 (v 4 - v 7 / 2), hsq0 (v 5 - 3 * v 7 / 4), hsq0 (v 6 - 3 * v 7 / 4)])
    have hz4 : v 4 - v 7 / 2 = 0 := sq_eq_zero_iff.mp (by
      linarith [hsq0 (v 0 - v 2 / 2), hsq0 (v 1 - v 3 / 2), hsq0 (v 2 - 2 * v 5 / 3),
        hsq0 (v 3 - 2 * v 6 / 3), hsq0 (v 4 - v 7 / 2), hsq0 (v 5 - 3 * v 7 / 4), hsq0 (v 6 - 3 * v 7 / 4)])
    have hz2 : v 2 - 2 * v 5 / 3 = 0 := sq_eq_zero_iff.mp (by
      linarith [hsq0 (v 0 - v 2 / 2), hsq0 (v 1 - v 3 / 2), hsq0 (v 2 - 2 * v 5 / 3),
        hsq0 (v 3 - 2 * v 6 / 3), hsq0 (v 4 - v 7 / 2), hsq0 (v 5 - 3 * v 7 / 4), hsq0 (v 6 - 3 * v 7 / 4)])
    have hz3 : v 3 - 2 * v 6 / 3 = 0 := sq_eq_zero_iff.mp (by
      linarith [hsq0 (v 0 - v 2 / 2), hsq0 (v 1 - v 3 / 2), hsq0 (v 2 - 2 * v 5 / 3),
        hsq0 (v 3 - 2 * v 6 / 3), hsq0 (v 4 - v 7 / 2), hsq0 (v 5 - 3 * v 7 / 4), hsq0 (v 6 - 3 * v 7 / 4)])
    have hz0 : v 0 - v 2 / 2 = 0 := sq_eq_zero_iff.mp (by
      linarith [hsq0 (v 0 - v 2 / 2), hsq0 (v 1 - v 3 / 2), hsq0 (v 2 - 2 * v 5 / 3),
        hsq0 (v 3 - 2 * v 6 / 3), hsq0 (v 4 - v 7 / 2), hsq0 (v 5 - 3 * v 7 / 4), hsq0 (v 6 - 3 * v 7 / 4)])
    have hz1 : v 1 - v 3 / 2 = 0 := sq_eq_zero_iff.mp (by
      linarith [hsq0 (v 0 - v 2 / 2), hsq0 (v 1 - v 3 / 2), hsq0 (v 2 - 2 * v 5 / 3),
        hsq0 (v 3 - 2 * v 6 / 3), hsq0 (v 4 - v 7 / 2), hsq0 (v 5 - 3 * v 7 / 4), hsq0 (v 6 - 3 * v 7 / 4)])
    refine ⟨v 7 / 4, fun i => ?_⟩
    fin_cases i
    · change v 0 = v 7 / 4 * (dimE7 0 : ℚ); rw [hd0]; linarith
    · change v 1 = v 7 / 4 * (dimE7 1 : ℚ); rw [hd1]; linarith
    · change v 2 = v 7 / 4 * (dimE7 2 : ℚ); rw [hd2]; linarith
    · change v 3 = v 7 / 4 * (dimE7 3 : ℚ); rw [hd3]; linarith
    · change v 4 = v 7 / 4 * (dimE7 4 : ℚ); rw [hd4]; linarith
    · change v 5 = v 7 / 4 * (dimE7 5 : ℚ); rw [hd5]; linarith
    · change v 6 = v 7 / 4 * (dimE7 6 : ℚ); rw [hd6]; linarith
    · change v 7 = v 7 / 4 * (dimE7 7 : ℚ); rw [hd7]; linarith
  · rintro ⟨c, hc⟩; funext i
    fin_cases i
    · change (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 0 = 0
      rw [hrow0, hc 0, hc 2, hd0, hd2]; ring
    · change (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 1 = 0
      rw [hrow1, hc 1, hc 3, hd1, hd3]; ring
    · change (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 2 = 0
      rw [hrow2, hc 2, hc 0, hc 5, hd2, hd0, hd5]; ring
    · change (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 3 = 0
      rw [hrow3, hc 3, hc 1, hc 6, hd3, hd1, hd6]; ring
    · change (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 4 = 0
      rw [hrow4, hc 4, hc 7, hd4, hd7]; ring
    · change (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 5 = 0
      rw [hrow5, hc 5, hc 2, hc 7, hd5, hd2, hd7]; ring
    · change (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 6 = 0
      rw [hrow6, hc 6, hc 3, hc 7, hd6, hd3, hd7]; ring
    · change (((cartanOfAdj adjE7).map (Int.cast : ℤ → ℚ)).mulVec v) 7 = 0
      rw [hrow7, hc 7, hc 4, hc 5, hc 6, hd7, hd4, hd5, hd6]; ring

lemma e8_sum9 (f : Fin 9 → ℚ) : ∑ i : Fin 9, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  have hs3 : (Fin.succ 2 : Fin 9) = 3 := rfl
  have hs4 : (Fin.succ 3 : Fin 9) = 4 := rfl
  have hs5 : (Fin.succ 4 : Fin 9) = 5 := rfl
  have hs6 : (Fin.succ 5 : Fin 9) = 6 := rfl
  have hs7 : (Fin.succ 6 : Fin 9) = 7 := rfl
  have hs8 : (Fin.succ 7 : Fin 9) = 8 := rfl
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

private lemma fin9_val_0 : (0 : Fin 9).val = 0 := rfl
private lemma fin9_val_1 : (1 : Fin 9).val = 1 := rfl
private lemma fin9_val_2 : (2 : Fin 9).val = 2 := rfl
private lemma fin9_val_3 : (3 : Fin 9).val = 3 := rfl
private lemma fin9_val_4 : (4 : Fin 9).val = 4 := rfl
private lemma fin9_val_5 : (5 : Fin 9).val = 5 := rfl
private lemma fin9_val_6 : (6 : Fin 9).val = 6 := rfl
private lemma fin9_val_7 : (7 : Fin 9).val = 7 := rfl
private lemma fin9_val_8 : (8 : Fin 9).val = 8 := rfl

lemma e8_row0 (v : Fin 9 → ℚ) : (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 0 = 2 * v 0 - v 1 := by
  rw [Matrix.mulVec, dotProduct, e8_sum9]; simp_rw [Matrix.map_apply, cartanE8_entry]
  simp only [adjE8, Matrix.of_apply, fin9_val_0, fin9_val_1, fin9_val_2, fin9_val_3, fin9_val_4, fin9_val_5, fin9_val_6, fin9_val_7, fin9_val_8]; norm_num; ring

lemma e8_row1 (v : Fin 9 → ℚ) : (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 1 = 2 * v 1 - v 0 - v 3 := by
  rw [Matrix.mulVec, dotProduct, e8_sum9]; simp_rw [Matrix.map_apply, cartanE8_entry]
  simp only [adjE8, Matrix.of_apply, fin9_val_0, fin9_val_1, fin9_val_2, fin9_val_3, fin9_val_4, fin9_val_5, fin9_val_6, fin9_val_7, fin9_val_8]; norm_num; ring

lemma e8_row2 (v : Fin 9 → ℚ) : (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 2 = 2 * v 2 - v 8 := by
  rw [Matrix.mulVec, dotProduct, e8_sum9]; simp_rw [Matrix.map_apply, cartanE8_entry]
  simp only [adjE8, Matrix.of_apply, fin9_val_0, fin9_val_1, fin9_val_2, fin9_val_3, fin9_val_4, fin9_val_5, fin9_val_6, fin9_val_7, fin9_val_8]; norm_num; ring

lemma e8_row3 (v : Fin 9 → ℚ) : (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 3 = 2 * v 3 - v 1 - v 5 := by
  rw [Matrix.mulVec, dotProduct, e8_sum9]; simp_rw [Matrix.map_apply, cartanE8_entry]
  simp only [adjE8, Matrix.of_apply, fin9_val_0, fin9_val_1, fin9_val_2, fin9_val_3, fin9_val_4, fin9_val_5, fin9_val_6, fin9_val_7, fin9_val_8]; norm_num; ring

lemma e8_row4 (v : Fin 9 → ℚ) : (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 4 = 2 * v 4 - v 6 := by
  rw [Matrix.mulVec, dotProduct, e8_sum9]; simp_rw [Matrix.map_apply, cartanE8_entry]
  simp only [adjE8, Matrix.of_apply, fin9_val_0, fin9_val_1, fin9_val_2, fin9_val_3, fin9_val_4, fin9_val_5, fin9_val_6, fin9_val_7, fin9_val_8]; norm_num; ring

lemma e8_row5 (v : Fin 9 → ℚ) : (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 5 = 2 * v 5 - v 3 - v 7 := by
  rw [Matrix.mulVec, dotProduct, e8_sum9]; simp_rw [Matrix.map_apply, cartanE8_entry]
  simp only [adjE8, Matrix.of_apply, fin9_val_0, fin9_val_1, fin9_val_2, fin9_val_3, fin9_val_4, fin9_val_5, fin9_val_6, fin9_val_7, fin9_val_8]; norm_num; ring

lemma e8_row6 (v : Fin 9 → ℚ) : (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 6 = 2 * v 6 - v 4 - v 8 := by
  rw [Matrix.mulVec, dotProduct, e8_sum9]; simp_rw [Matrix.map_apply, cartanE8_entry]
  simp only [adjE8, Matrix.of_apply, fin9_val_0, fin9_val_1, fin9_val_2, fin9_val_3, fin9_val_4, fin9_val_5, fin9_val_6, fin9_val_7, fin9_val_8]; norm_num; ring

lemma e8_row7 (v : Fin 9 → ℚ) : (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 7 = 2 * v 7 - v 5 - v 8 := by
  rw [Matrix.mulVec, dotProduct, e8_sum9]; simp_rw [Matrix.map_apply, cartanE8_entry]
  simp only [adjE8, Matrix.of_apply, fin9_val_0, fin9_val_1, fin9_val_2, fin9_val_3, fin9_val_4, fin9_val_5, fin9_val_6, fin9_val_7, fin9_val_8]; norm_num; ring

lemma e8_row8 (v : Fin 9 → ℚ) : (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 8 = 2 * v 8 - v 2 - v 6 - v 7 := by
  rw [Matrix.mulVec, dotProduct, e8_sum9]; simp_rw [Matrix.map_apply, cartanE8_entry]
  simp only [adjE8, Matrix.of_apply, fin9_val_0, fin9_val_1, fin9_val_2, fin9_val_3, fin9_val_4, fin9_val_5, fin9_val_6, fin9_val_7, fin9_val_8]; norm_num; ring

lemma e8_psd_ker (v : Fin 9 → ℚ) :
    0 ≤ dotProduct v (((cartanOfAdj adjE8).map Int.cast).mulVec v) ∧
      (((cartanOfAdj adjE8).map Int.cast).mulVec v = 0 ↔ ∃ c : ℚ, ∀ i, v i = c * dimE8 i) := by
  have hd0 : (dimE8 0 : ℚ) = 1 := by exact_mod_cast (rfl : dimE8 0 = 1)
  have hd1 : (dimE8 1 : ℚ) = 2 := by exact_mod_cast (rfl : dimE8 1 = 2)
  have hd2 : (dimE8 2 : ℚ) = 3 := by exact_mod_cast (rfl : dimE8 2 = 3)
  have hd3 : (dimE8 3 : ℚ) = 3 := by exact_mod_cast (rfl : dimE8 3 = 3)
  have hd4 : (dimE8 4 : ℚ) = 2 := by exact_mod_cast (rfl : dimE8 4 = 2)
  have hd5 : (dimE8 5 : ℚ) = 4 := by exact_mod_cast (rfl : dimE8 5 = 4)
  have hd6 : (dimE8 6 : ℚ) = 4 := by exact_mod_cast (rfl : dimE8 6 = 4)
  have hd7 : (dimE8 7 : ℚ) = 5 := by exact_mod_cast (rfl : dimE8 7 = 5)
  have hd8 : (dimE8 8 : ℚ) = 6 := by exact_mod_cast (rfl : dimE8 8 = 6)
  have hq : dotProduct v (((cartanOfAdj adjE8).map Int.cast).mulVec v) =
      2 * (v 0 - v 1 / 2) ^ 2 + (3 / 2 : ℚ) * (v 1 - 2 * v 3 / 3) ^ 2 +
      2 * (v 2 - v 8 / 2) ^ 2 + (4 / 3 : ℚ) * (v 3 - 3 * v 5 / 4) ^ 2 +
      2 * (v 4 - v 6 / 2) ^ 2 + (5 / 4 : ℚ) * (v 5 - 4 * v 7 / 5) ^ 2 +
      (3 / 2 : ℚ) * (v 6 - 2 * v 8 / 3) ^ 2 + (6 / 5 : ℚ) * (v 7 - 5 * v 8 / 6) ^ 2 := by
    rw [dotProduct, e8_sum9, e8_row0, e8_row1, e8_row2, e8_row3, e8_row4, e8_row5, e8_row6, e8_row7, e8_row8]
    ring
  refine ⟨by rw [hq]; positivity, ?_⟩
  constructor
  · intro h0
    have hz : dotProduct v (((cartanOfAdj adjE8).map Int.cast).mulVec v) = 0 := by rw [h0, dotProduct_zero]
    rw [hq] at hz
    have s0 : 0 ≤ (v 0 - v 1 / 2) ^ 2 := sq_nonneg _
    have s1 : 0 ≤ (v 1 - 2 * v 3 / 3) ^ 2 := sq_nonneg _
    have s2 : 0 ≤ (v 2 - v 8 / 2) ^ 2 := sq_nonneg _
    have s3 : 0 ≤ (v 3 - 3 * v 5 / 4) ^ 2 := sq_nonneg _
    have s4 : 0 ≤ (v 4 - v 6 / 2) ^ 2 := sq_nonneg _
    have s5 : 0 ≤ (v 5 - 4 * v 7 / 5) ^ 2 := sq_nonneg _
    have s6 : 0 ≤ (v 6 - 2 * v 8 / 3) ^ 2 := sq_nonneg _
    have s7 : 0 ≤ (v 7 - 5 * v 8 / 6) ^ 2 := sq_nonneg _
    have hz7 : v 7 - 5 * v 8 / 6 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz6 : v 6 - 2 * v 8 / 3 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz2 : v 2 - v 8 / 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz5 : v 5 - 4 * v 7 / 5 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz4 : v 4 - v 6 / 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz3 : v 3 - 3 * v 5 / 4 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz1 : v 1 - 2 * v 3 / 3 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz0 : v 0 - v 1 / 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    refine ⟨v 8 / 6, fun i => ?_⟩
    fin_cases i
    · change v 0 = v 8 / 6 * (dimE8 0 : ℚ); rw [hd0]; linarith
    · change v 1 = v 8 / 6 * (dimE8 1 : ℚ); rw [hd1]; linarith
    · change v 2 = v 8 / 6 * (dimE8 2 : ℚ); rw [hd2]; linarith
    · change v 3 = v 8 / 6 * (dimE8 3 : ℚ); rw [hd3]; linarith
    · change v 4 = v 8 / 6 * (dimE8 4 : ℚ); rw [hd4]; linarith
    · change v 5 = v 8 / 6 * (dimE8 5 : ℚ); rw [hd5]; linarith
    · change v 6 = v 8 / 6 * (dimE8 6 : ℚ); rw [hd6]; linarith
    · change v 7 = v 8 / 6 * (dimE8 7 : ℚ); rw [hd7]; linarith
    · change v 8 = v 8 / 6 * (dimE8 8 : ℚ); rw [hd8]; linarith
  · rintro ⟨c, hc⟩; funext i
    fin_cases i
    · change (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 0 = 0
      rw [e8_row0, hc 0, hc 1, hd0, hd1]; ring
    · change (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 1 = 0
      rw [e8_row1, hc 1, hc 0, hc 3, hd1, hd0, hd3]; ring
    · change (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 2 = 0
      rw [e8_row2, hc 2, hc 8, hd2, hd8]; ring
    · change (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 3 = 0
      rw [e8_row3, hc 3, hc 1, hc 5, hd3, hd1, hd5]; ring
    · change (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 4 = 0
      rw [e8_row4, hc 4, hc 6, hd4, hd6]; ring
    · change (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 5 = 0
      rw [e8_row5, hc 5, hc 3, hc 7, hd5, hd3, hd7]; ring
    · change (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 6 = 0
      rw [e8_row6, hc 6, hc 4, hc 8, hd6, hd4, hd8]; ring
    · change (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 7 = 0
      rw [e8_row7, hc 7, hc 5, hc 8, hd7, hd5, hd8]; ring
    · change (((cartanOfAdj adjE8).map (Int.cast : ℤ → ℚ)).mulVec v) 8 = 0
      rw [e8_row8, hc 8, hc 2, hc 6, hc 7, hd8, hd2, hd6, hd7]; ring

lemma q8_ok (g : Fin 8) :
    (q8SU2 g).conjTranspose * q8SU2 g = 1 ∧ (q8SU2 g).det = 1 ∧ (q8SU2 g).trace = (charQ8 4 g : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext; intro a b
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    fin_cases g <;> fin_cases a <;> fin_cases b <;>
      (simp only [q8SU2, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
         Complex.star_def, map_zero, map_one, map_neg, Complex.conj_I,
         mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, neg_neg, neg_zero,
         add_zero, zero_add, Complex.I_mul_I])
  · fin_cases g <;>
      (rw [Matrix.det_fin_two];
       simp only [q8SU2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, mul_one, one_mul,
         mul_neg, neg_mul, neg_neg, sub_zero, zero_sub, Complex.I_mul_I])
  · fin_cases g <;>
      (rw [Matrix.trace, Fin.sum_univ_two]
       simp [q8SU2, charQ8, Matrix.diag]; try ring)

end OMA.P_mo_383781

open OMA.P_mo_383781 OMA.S_mo_383781 in
theorem OMA.solution : type_of% @OMA.S_mo_383781.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    constructor
    · funext i
      simp only [Matrix.mulVec, dotProduct, cartanAaff, Matrix.of_apply, mul_one, Pi.zero_apply]
      have hsucc : (i.val + 1) % n ≠ i.val := by
        intro heq; by_cases h : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt h] at heq; omega
        · have : i.val + 1 = n := by omega
          rw [this, Nat.mod_self] at heq; omega
      have hpred_val : (i.val + n - 1) % n < n := Nat.mod_lt _ (by omega)
      let p : Fin n := ⟨(i.val + n - 1) % n, hpred_val⟩
      let s : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hpi : p ≠ i := by
        intro h; have hv := congrArg Fin.val h; dsimp [p] at hv
        by_cases h0 : i.val = 0
        · rw [h0] at hv; simp only [zero_add] at hv
          rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv; omega
        · have : (i.val + n - 1) % n = i.val - 1 := by
            have he : i.val + n - 1 = (i.val - 1) + n := by omega
            rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      have hsi : s ≠ i := fun h => hsucc (congrArg Fin.val h)
      have hps : ∀ j : Fin n, j ≠ i → ((j.val + 1) % n = i.val ↔ j = p) := by
        intro j _
        exact ⟨fun hj => Fin.ext (by
          dsimp [p]
          by_cases h0 : i.val = 0
          · rw [h0] at hj ⊢; simp only [zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
            by_cases hlt : j.val + 1 < n
            · rw [Nat.mod_eq_of_lt hlt] at hj; omega
            · omega
          · by_cases hlt : j.val + 1 < n
            · rw [Nat.mod_eq_of_lt hlt] at hj
              have he : i.val + n - 1 = (i.val - 1) + n := by omega
              rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · have hj_eq : j.val + 1 = n := by omega
              rw [hj_eq, Nat.mod_self] at hj; omega),
        fun hjp => by
          rw [hjp]; dsimp [p]
          by_cases h0 : i.val = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
            rw [show n - 1 + 1 = n by omega, Nat.mod_self]
          · have he : i.val + n - 1 = (i.val - 1) + n := by omega
            rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
            rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]⟩
      have hsum : (∑ j : Fin n, (if i = j then (2 : ℤ)
          else (if (i.val + 1) % n = j.val then -1 else 0) +
               (if (j.val + 1) % n = i.val then -1 else 0))) =
          2 + (∑ j : Fin n, if j = s then (-1 : ℤ) else 0) +
              (∑ j : Fin n, if j = p then (-1 : ℤ) else 0) := by
        have h1 : ∀ j : Fin n, (if i = j then (2 : ℤ)
            else (if (i.val + 1) % n = j.val then -1 else 0) +
                 (if (j.val + 1) % n = i.val then -1 else 0)) =
            (if j = i then (2 : ℤ) else 0) +
            (if j = s then (-1 : ℤ) else 0) +
            (if j = p then (-1 : ℤ) else 0) := by
          intro j
          by_cases hij : j = i
          · subst hij; simp [hsi.symm, hpi.symm]
          · have hsj : (i.val + 1) % n = j.val ↔ j = s := by
              constructor
              · intro h; exact Fin.ext h.symm
              · rintro rfl; rfl
            rw [if_neg (Ne.symm hij), if_neg hij, zero_add]
            rw [if_congr hsj rfl rfl, if_congr (hps j hij) rfl rfl]
        simp_rw [h1, Finset.sum_add_distrib]
        simp
      rw [hsum]; simp
    · simp
  · exact ⟨by funext i; fin_cases i <;> decide, by decide, det_D4⟩
  · exact ⟨by funext i; fin_cases i <;> decide, by decide, det_E6⟩
  · exact ⟨by funext i; fin_cases i <;> decide, by decide, det_E7⟩
  · exact ⟨by funext i; fin_cases i <;> decide, by decide, det_E8⟩
  · -- D̃_4 PSD + kernel
    intro v
    have hq : dotProduct v (((cartanOfAdj adjD4).map Int.cast).mulVec v) =
        2 * (v 0 - v 4 / 2) ^ 2 + 2 * (v 1 - v 4 / 2) ^ 2 +
        2 * (v 2 - v 4 / 2) ^ 2 + 2 * (v 3 - v 4 / 2) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, cartanOfAdj_apply, adjD4, Fin.sum_univ_five, Fin.isValue]; ring
    refine ⟨by rw [hq]; positivity, ?_⟩
    constructor
    · intro h0
      have hz : dotProduct v (((cartanOfAdj adjD4).map Int.cast).mulVec v) = 0 := by rw [h0, dotProduct_zero]
      rw [hq] at hz
      have h1 : v 0 = v 4 / 2 := by nlinarith
      have h2 : v 1 = v 4 / 2 := by nlinarith
      have h3 : v 2 = v 4 / 2 := by nlinarith
      have h4 : v 3 = v 4 / 2 := by nlinarith
      exact ⟨v 4 / 2, fun i => by fin_cases i <;> simp [dimD4] <;> linarith⟩
    · rintro ⟨c, hc⟩; funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, hc, Fin.sum_univ_five]
      fin_cases i <;> (simp [cartanOfAdj_apply, adjD4, dimD4]; ring)
  · -- Ẽ_6 PSD + kernel
    intro v
    have hq : dotProduct v (((cartanOfAdj adjE6).map Int.cast).mulVec v) =
        2 * (v 0 - v 3 / 2) ^ 2 + 2 * (v 1 - v 4 / 2) ^ 2 + 2 * (v 2 - v 5 / 2) ^ 2 +
        (3 / 2 : ℚ) * (v 3 - 2 * v 6 / 3) ^ 2 + (3 / 2 : ℚ) * (v 4 - 2 * v 6 / 3) ^ 2 +
        (3 / 2 : ℚ) * (v 5 - 2 * v 6 / 3) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, cartanOfAdj_apply, adjE6, Fin.sum_univ_seven, Fin.isValue]; ring
    refine ⟨by rw [hq]; positivity, ?_⟩
    constructor
    · intro h0
      have hz : dotProduct v (((cartanOfAdj adjE6).map Int.cast).mulVec v) = 0 := by rw [h0, dotProduct_zero]
      rw [hq] at hz
      have h3 : v 3 = 2 * v 6 / 3 := by nlinarith
      have h4 : v 4 = 2 * v 6 / 3 := by nlinarith
      have h5 : v 5 = 2 * v 6 / 3 := by nlinarith
      have h0' : v 0 = v 3 / 2 := by nlinarith
      have h1 : v 1 = v 4 / 2 := by nlinarith
      have h2 : v 2 = v 5 / 2 := by nlinarith
      exact ⟨v 6 / 3, fun i => by fin_cases i <;> simp [dimE6] <;> linarith⟩
    · rintro ⟨c, hc⟩; funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, hc, Fin.sum_univ_seven]
      fin_cases i <;> (simp [cartanOfAdj_apply, adjE6, dimE6]; ring)
  · exact e7_psd_ker
  · exact e8_psd_ker
  · exact q8_ok
  · have h : ∀ i j : Fin 5, (∑ g : Fin 8, charQ8 i g * charQ8 j g) = if i = j then 8 else 0 := by decide
    exact h
  · have h : ∀ i : Fin 5, ∀ g : Fin 8, charQ8 4 g * charQ8 i g = ∑ j : Fin 5, adjD4 i j * charQ8 j g := by decide
    exact h
