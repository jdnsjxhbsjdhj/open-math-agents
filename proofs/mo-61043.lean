import OMAStatements.S_mo_61043
import Mathlib

namespace OMA.P_mo_61043

open OMA.S_mo_61043

lemma e8_entry (i j : Fin 8) :
    ((cartanE8.map (Int.cast : ℤ → ℚ)) i j) = (cartanE8 i j : ℚ) := rfl

lemma e8_row0 (u : Fin 8 → ℚ) : (((cartanE8.map (Int.cast : ℤ → ℚ)).mulVec u) 0) = 2 * u 0 - u 2 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  simp only [Matrix.map_apply, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff]; ring

lemma e8_row1 (u : Fin 8 → ℚ) : (((cartanE8.map (Int.cast : ℤ → ℚ)).mulVec u) 1) = 2 * u 1 - u 3 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  simp only [Matrix.map_apply, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff]; ring

lemma e8_row2 (u : Fin 8 → ℚ) : (((cartanE8.map (Int.cast : ℤ → ℚ)).mulVec u) 2) = 2 * u 2 - u 0 - u 3 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  simp only [Matrix.map_apply, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff]; ring

lemma e8_row3 (u : Fin 8 → ℚ) : (((cartanE8.map (Int.cast : ℤ → ℚ)).mulVec u) 3) = 2 * u 3 - u 1 - u 2 - u 4 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  simp only [Matrix.map_apply, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff]; ring

lemma e8_row4 (u : Fin 8 → ℚ) : (((cartanE8.map (Int.cast : ℤ → ℚ)).mulVec u) 4) = 2 * u 4 - u 3 - u 5 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  simp only [Matrix.map_apply, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff]; ring

lemma e8_row5 (u : Fin 8 → ℚ) : (((cartanE8.map (Int.cast : ℤ → ℚ)).mulVec u) 5) = 2 * u 5 - u 4 - u 6 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  simp only [Matrix.map_apply, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff]; ring

lemma e8_row6 (u : Fin 8 → ℚ) : (((cartanE8.map (Int.cast : ℤ → ℚ)).mulVec u) 6) = 2 * u 6 - u 5 - u 7 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  simp only [Matrix.map_apply, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff]; ring

lemma e8_row7 (u : Fin 8 → ℚ) : (((cartanE8.map (Int.cast : ℤ → ℚ)).mulVec u) 7) = 2 * u 7 - u 6 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  simp only [Matrix.map_apply, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff]; ring

lemma e8_pd (u : Fin 8 → ℚ) :
    0 ≤ dotProduct u ((cartanE8.map Int.cast).mulVec u) ∧
      (dotProduct u ((cartanE8.map Int.cast).mulVec u) = 0 ↔ u = 0) := by
  have hq : dotProduct u ((cartanE8.map Int.cast).mulVec u) =
      2 * (u 0 - u 2 / 2) ^ 2 +
      2 * (u 1 - u 3 / 2) ^ 2 +
      (3 / 2 : ℚ) * (u 2 - 2 * u 3 / 3) ^ 2 +
      (5 / 6 : ℚ) * (u 3 - 6 * u 4 / 5) ^ 2 +
      (4 / 5 : ℚ) * (u 4 - 5 * u 5 / 4) ^ 2 +
      (3 / 4 : ℚ) * (u 5 - 4 * u 6 / 3) ^ 2 +
      (2 / 3 : ℚ) * (u 6 - 3 * u 7 / 2) ^ 2 +
      (1 / 2 : ℚ) * u 7 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_eight, e8_row0, e8_row1, e8_row2, e8_row3,
      e8_row4, e8_row5, e8_row6, e8_row7]
    ring
  refine ⟨by rw [hq]; positivity, ?_⟩
  constructor
  · intro hz; rw [hq] at hz
    have s0 : 0 ≤ (u 0 - u 2 / 2) ^ 2 := sq_nonneg _
    have s1 : 0 ≤ (u 1 - u 3 / 2) ^ 2 := sq_nonneg _
    have s2 : 0 ≤ (u 2 - 2 * u 3 / 3) ^ 2 := sq_nonneg _
    have s3 : 0 ≤ (u 3 - 6 * u 4 / 5) ^ 2 := sq_nonneg _
    have s4 : 0 ≤ (u 4 - 5 * u 5 / 4) ^ 2 := sq_nonneg _
    have s5 : 0 ≤ (u 5 - 4 * u 6 / 3) ^ 2 := sq_nonneg _
    have s6 : 0 ≤ (u 6 - 3 * u 7 / 2) ^ 2 := sq_nonneg _
    have s7 : 0 ≤ u 7 ^ 2 := sq_nonneg _
    have h7 : u 7 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h6 : u 6 - 3 * u 7 / 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h5 : u 5 - 4 * u 6 / 3 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h4 : u 4 - 5 * u 5 / 4 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h3 : u 3 - 6 * u 4 / 5 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h2 : u 2 - 2 * u 3 / 3 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h1 : u 1 - u 3 / 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h0 : u 0 - u 2 / 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    funext i; fin_cases i <;> dsimp <;> linarith
  · rintro rfl; simp

def e8U : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i j =>
  if i = j then 1
  else if (i.val = 0 ∧ j.val = 2) then -1/2
  else if (i.val = 1 ∧ j.val = 3) then -1/2
  else if (i.val = 2 ∧ j.val = 3) then -2/3
  else if (i.val = 3 ∧ j.val = 4) then -6/5
  else if (i.val = 4 ∧ j.val = 5) then -5/4
  else if (i.val = 5 ∧ j.val = 6) then -4/3
  else if (i.val = 6 ∧ j.val = 7) then -3/2
  else 0

def e8Dvec : Fin 8 → ℚ := fun i =>
  match i.val with
  | 0 => 2 | 1 => 2 | 2 => 3/2 | 3 => 5/6 | 4 => 4/5 | 5 => 3/4 | 6 => 2/3 | _ => 1/2

def e8D : Matrix (Fin 8) (Fin 8) ℚ := Matrix.diagonal e8Dvec

lemma e8_fac_r (i : Fin 8) (hi : ∀ j : Fin 8,
    ∑ a : Fin 8, e8U a i * e8Dvec a * e8U a j = (cartanE8 i j : ℚ)) :
    ∀ j : Fin 8, (e8U.transpose * e8D * e8U) i j = (cartanE8.map (Int.cast : ℤ → ℚ)) i j := by
  intro j
  rw [Matrix.mul_apply, Fin.sum_univ_eight]
  simp_rw [e8D, Matrix.mul_diagonal, Matrix.transpose_apply]
  simpa [Fin.sum_univ_eight, Matrix.map_apply] using hi j

lemma e8_fac_0 (j : Fin 8) : (e8U.transpose * e8D * e8U) 0 j = (cartanE8.map (Int.cast : ℤ → ℚ)) 0 j :=
  e8_fac_r 0 (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_eight, e8U, e8Dvec, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff])) j

lemma e8_fac_1 (j : Fin 8) : (e8U.transpose * e8D * e8U) 1 j = (cartanE8.map (Int.cast : ℤ → ℚ)) 1 j :=
  e8_fac_r 1 (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_eight, e8U, e8Dvec, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff])) j

lemma e8_fac_2 (j : Fin 8) : (e8U.transpose * e8D * e8U) 2 j = (cartanE8.map (Int.cast : ℤ → ℚ)) 2 j :=
  e8_fac_r 2 (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_eight, e8U, e8Dvec, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff])) j

lemma e8_fac_3 (j : Fin 8) : (e8U.transpose * e8D * e8U) 3 j = (cartanE8.map (Int.cast : ℤ → ℚ)) 3 j :=
  e8_fac_r 3 (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_eight, e8U, e8Dvec, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff])) j

lemma e8_fac_4 (j : Fin 8) : (e8U.transpose * e8D * e8U) 4 j = (cartanE8.map (Int.cast : ℤ → ℚ)) 4 j :=
  e8_fac_r 4 (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_eight, e8U, e8Dvec, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff])) j

lemma e8_fac_5 (j : Fin 8) : (e8U.transpose * e8D * e8U) 5 j = (cartanE8.map (Int.cast : ℤ → ℚ)) 5 j :=
  e8_fac_r 5 (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_eight, e8U, e8Dvec, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff])) j

lemma e8_fac_6 (j : Fin 8) : (e8U.transpose * e8D * e8U) 6 j = (cartanE8.map (Int.cast : ℤ → ℚ)) 6 j :=
  e8_fac_r 6 (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_eight, e8U, e8Dvec, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff])) j

lemma e8_fac_7 (j : Fin 8) : (e8U.transpose * e8D * e8U) 7 j = (cartanE8.map (Int.cast : ℤ → ℚ)) 7 j :=
  e8_fac_r 7 (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_eight, e8U, e8Dvec, cartanE8, Matrix.of_apply]; norm_num [Fin.ext_iff])) j

lemma e8_fac_entry (i j : Fin 8) :
    (e8U.transpose * e8D * e8U) i j = (cartanE8.map (Int.cast : ℤ → ℚ)) i j := by
  fin_cases i
  · exact e8_fac_0 j
  · exact e8_fac_1 j
  · exact e8_fac_2 j
  · exact e8_fac_3 j
  · exact e8_fac_4 j
  · exact e8_fac_5 j
  · exact e8_fac_6 j
  · exact e8_fac_7 j

lemma det_cartanE8 : cartanE8.det = 1 := by
  have hU_tri : e8U.IsUpperTriangular := by
    intro i j hij
    have hlt : j.val < i.val := hij
    simp only [e8U, Matrix.of_apply]
    have hne : i ≠ j := fun h => by subst h; omega
    simp only [hne, ↓reduceIte]
    have h02 : ¬(i.val = 0 ∧ j.val = 2) := by omega
    have h13 : ¬(i.val = 1 ∧ j.val = 3) := by omega
    have h23 : ¬(i.val = 2 ∧ j.val = 3) := by omega
    have h34 : ¬(i.val = 3 ∧ j.val = 4) := by omega
    have h45 : ¬(i.val = 4 ∧ j.val = 5) := by omega
    have h56 : ¬(i.val = 5 ∧ j.val = 6) := by omega
    have h67 : ¬(i.val = 6 ∧ j.val = 7) := by omega
    simp only [h02, h13, h23, h34, h45, h56, h67, ↓reduceIte]
  have hfac : e8U.transpose * e8D * e8U = cartanE8.map (Int.cast : ℤ → ℚ) :=
    Matrix.ext e8_fac_entry
  have hUdet : e8U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri, Fin.prod_univ_eight]
    simp only [e8U, Matrix.of_apply]; norm_num
  have hDdet : e8D.det = 1 := by
    rw [e8D, Matrix.det_diagonal, Fin.prod_univ_eight]
    simp only [e8Dvec]; norm_num
  have hQ : (cartanE8.map (Int.cast : ℤ → ℚ)).det = 1 := by
    rw [← hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hUdet, hDdet]; norm_num
  have hcast : ((cartanE8.det : ℤ) : ℚ) = (cartanE8.map (Int.cast : ℤ → ℚ)).det := by
    simpa using (Int.castRingHom ℚ).map_det cartanE8
  exact_mod_cast hcast.trans hQ

lemma k3Form_sym (v w : K3Vec) : k3Form v w = k3Form w v := by
  have hU : ∀ p q : Fin 2 → ℤ, dotProduct p (hypU.mulVec q) = dotProduct q (hypU.mulVec p) := by
    intro p q; simp [dotProduct, Matrix.mulVec, hypU, Fin.sum_univ_two]; ring
  have hE : ∀ p q : Fin 8 → ℤ, dotProduct p (cartanE8.mulVec q) = dotProduct q (cartanE8.mulVec p) := by
    intro p q
    have hsymE : cartanE8.transpose = cartanE8 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have hvmt : Matrix.vecMul p cartanE8 = cartanE8.transpose.mulVec p := by
      funext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    calc dotProduct p (cartanE8.mulVec q)
        = dotProduct (Matrix.vecMul p cartanE8) q := by rw [Matrix.dotProduct_mulVec]
      _ = dotProduct (cartanE8.transpose.mulVec p) q := by rw [hvmt]
      _ = dotProduct q (cartanE8.mulVec p) := by rw [hsymE, dotProduct_comm]
  simp only [k3Form, LinearMap.mk₂_apply]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => hU _ _
  · exact Finset.sum_congr rfl fun l _ => hE _ _

end OMA.P_mo_61043

open OMA.P_mo_61043 OMA.S_mo_61043 in
theorem OMA.solution : type_of% @OMA.S_mo_61043.main := by
  intro L _ B hsym n x α β
  refine ⟨?_, ?_, ?_, ?_, by ring, by ring, ?_, k3Form_sym, ?_, ?_, e8_pd, ?_⟩
  · intro c d
    change ((B (c + d) (c + d) : ℤ) : ZMod 4) =
      ((B c c : ℤ) : ZMod 4) + ((B d d : ℤ) : ZMod 4) + (2 : ZMod 4) * ((B c d : ℤ) : ZMod 4)
    have hcalc : B (c + d) (c + d) = B c c + B d d + 2 * B c d := by
      simp only [map_add, LinearMap.add_apply, hsym d c]; ring
    rw [hcalc]; push_cast; ring
  · intro c
    change (((B c c : ℤ) : ZMod 4).val) % 2 = ((B c c : ℤ) : ZMod 2).val
    have h4 : ((((B c c : ℤ) : ZMod 4).val : ℕ) : ℤ) = B c c % 4 := ZMod.val_intCast (B c c)
    have h2 : ((((B c c : ℤ) : ZMod 2).val : ℕ) : ℤ) = B c c % 2 := ZMod.val_intCast (B c c)
    omega
  · intro heven q
    induction q using Submodule.Quotient.induction_on with
    | _ c =>
      rcases heven c with ⟨k, hk⟩
      change (((B c c : ℤ) : ZMod 4) = 0 ∨ ((B c c : ℤ) : ZMod 4) = 2)
      rw [hk]; push_cast
      have h2 : (2 : ZMod 4) * ((k : ZMod 4)) = 0 ∨ (2 : ZMod 4) * ((k : ZMod 4)) = 2 := by
        have hk4 : ((k : ZMod 4)) = 0 ∨ ((k : ZMod 4)) = 1 ∨ ((k : ZMod 4)) = 2 ∨ ((k : ZMod 4)) = 3 := by
          generalize (k : ZMod 4) = z; fin_cases z
          · left; rfl
          · right; left; rfl
          · right; right; left; rfl
          · right; right; right; rfl
        rcases hk4 with h | h | h | h <;> rw [h] <;> decide
      exact h2
  · rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [show (2 : Polynomial (ZMod 2)) = Polynomial.C (2 : ZMod 2) from rfl]
      simp [show (2 : ZMod 2) = 0 by decide]
    calc (1 + x i) ^ 2 = 1 + 2 * x i + x i ^ 2 := by ring
      _ = 1 + x i ^ 2 := by rw [h2, zero_mul, add_zero]
  · have hcalc : (α - β) ^ 2 = (α + β) ^ 2 - 4 * (α * β) := by ring
    rw [hcalc]; push_cast
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul, sub_zero]
  · intro v
    have hU : ∀ p : Fin 2 → ℤ, 2 ∣ dotProduct p (hypU.mulVec p) := by
      intro p
      refine ⟨p 0 * p 1, ?_⟩
      simp [dotProduct, Matrix.mulVec, hypU, Fin.sum_univ_two]; ring
    have hE : ∀ p : Fin 8 → ℤ, 2 ∣ dotProduct p (cartanE8.mulVec p) := by
      intro p
      have hsum : dotProduct p (cartanE8.mulVec p) =
          2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + p 4 ^ 2 + p 5 ^ 2 + p 6 ^ 2 + p 7 ^ 2 -
            p 0 * p 2 - p 1 * p 3 - p 2 * p 3 - p 3 * p 4 - p 4 * p 5 - p 5 * p 6 - p 6 * p 7) := by
        simp [dotProduct, Matrix.mulVec, cartanE8, Fin.sum_univ_eight]; ring
      exact ⟨_, hsum⟩
    simp only [k3Form, LinearMap.mk₂_apply]
    exact dvd_sub (Finset.dvd_sum fun k _ => hU _) (Finset.dvd_sum fun l _ => hE _)
  · have hUdet : hypU.det = -1 := by
      rw [Matrix.det_fin_two]; simp [hypU]
    have hEdet : cartanE8.det = 1 := det_cartanE8
    have hneg : (-cartanE8).det = 1 := by
      rw [Matrix.det_neg, Fintype.card_fin, hEdet]; norm_num
    exact ⟨hUdet, hEdet, by rw [hUdet, hneg]; norm_num⟩
  · intro _
    refine ⟨(fun k => if k = 0 then ![1, 1] else 0, 0), ?_⟩
    change ((k3Form (fun k => if k = 0 then ![1, 1] else 0, 0)
      (fun k => if k = 0 then ![1, 1] else 0, 0) : ℤ) : ZMod 4) = 2
    have hval : k3Form (fun k => if k = 0 then ![1, 1] else 0, 0)
        (fun k => if k = 0 then ![1, 1] else 0, 0) = 2 := by
      simp [k3Form, LinearMap.mk₂_apply, Fin.sum_univ_three, dotProduct, Matrix.mulVec, hypU,
        Fin.sum_univ_two]
    rw [hval]; decide
