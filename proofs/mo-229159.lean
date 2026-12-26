import OMAStatements.S_mo_229159
import Mathlib

namespace OMA_Helpers
open Matrix OMA.S_mo_229159

lemma dvd_dot {n : ℕ} (x v : Fin n → ℤ) (h : ∀ i, (2 : ℤ) ∣ v i) : (2 : ℤ) ∣ x ⬝ᵥ v := by
  unfold dotProduct
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _

lemma diag_mod {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (h : Q.IsSymm) (x : Fin n → ℤ) :
    (2 : ℤ) ∣ x ⬝ᵥ Q *ᵥ x - x ⬝ᵥ Q.diag := by
  have key : ∑ p : Fin n × Fin n,
      (if p.1 = p.2 then (0 : ZMod 2) else ((x p.1 * (Q p.1 p.2 * x p.2) : ℤ) : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ _
      by_cases hij : i = j
      · simp [hij]
      · have hji : ¬ j = i := fun e => hij e.symm
        simp only [hij, hji, if_false]
        rw [h.apply i j, show x j * (Q i j * x i) = x i * (Q i j * x j) by ring]
        exact CharTwo.add_self_eq_zero _
    · rintro ⟨i, j⟩ _ hne heq
      simp only [Prod.mk.injEq] at heq
      exact hne (by simp [heq.2])
    · intro p _; exact Finset.mem_univ _
    · rintro ⟨i, j⟩ _; rfl
  have e : x ⬝ᵥ Q *ᵥ x - x ⬝ᵥ Q.diag = ∑ p : Fin n × Fin n,
      (if p.1 = p.2 then 0 else x p.1 * (Q p.1 p.2 * x p.2))
      + ∑ i, (x i * (Q i i * x i) - x i * Q i i) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    simp only [dotProduct, mulVec, diag_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, (if i = j then 0 else x i * (Q i j * x j))
        = ∑ j, x i * (Q i j * x j) - x i * (Q i i * x i) := by
      rw [eq_sub_iff_add_eq]
      have h2 : x i * (Q i i * x i) = ∑ j, if i = j then x i * (Q i j * x j) else 0 := by simp
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [this, Finset.mul_sum]; ring
  rw [e]
  refine dvd_add ?_ (Finset.dvd_sum fun i _ => ?_)
  · have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ p : Fin n × Fin n,
      (if p.1 = p.2 then 0 else x p.1 * (Q p.1 p.2 * x p.2))) 2).1 (by
        rw [← key, Int.cast_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp)
    exact_mod_cast h3
  · have : (2 : ℤ) ∣ x i * (x i - 1) := by
      have := Int.even_mul_pred_self (x i)
      exact this.two_dvd
    rw [show x i * (Q i i * x i) - x i * Q i i = Q i i * (x i * (x i - 1)) by ring]
    exact dvd_mul_of_dvd_right this _

lemma wu_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (h : Q.IsSymm) (v : Fin n → ℤ) :
    IsWu Q v ↔ ∀ i, (2 : ℤ) ∣ (Q *ᵥ v) i - Q i i := by
  constructor
  · intro hv i
    have h1 := hv (Pi.single i 1)
    have h2 := diag_mod Q h (Pi.single i 1)
    simp only [single_one_dotProduct, diag_apply] at h1 h2
    omega
  · intro hv x
    have h2 := diag_mod Q h x
    have h3 : (2 : ℤ) ∣ x ⬝ᵥ Q *ᵥ v - x ⬝ᵥ Q.diag := by
      rw [← dotProduct_sub]
      exact dvd_dot _ _ hv
    omega

lemma wu_unique {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (h : Q.IsSymm) (hd : IsUnit Q.det)
    (v v' : Fin n → ℤ) (hv : IsWu Q v) (hv' : IsWu Q v') (i : Fin n) : (2 : ℤ) ∣ v i - v' i := by
  rw [wu_iff Q h] at hv hv'
  have e : v - v' = Q⁻¹ *ᵥ (Q *ᵥ v - Q *ᵥ v') := by
    rw [← mulVec_sub, mulVec_mulVec, nonsing_inv_mul Q hd, one_mulVec]
  rw [← Pi.sub_apply, e]
  refine dvd_dot _ _ fun j => ?_
  have h1 := hv j
  have h2 := hv' j
  rw [Pi.sub_apply]
  omega

lemma e8_form (x : Fin 8 → ℤ) : x ⬝ᵥ E8 *ᵥ x =
    2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
      - x 0 * x 1 - x 1 * x 2 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 4 * x 7) := by
  have e : E8 *ᵥ x = ![2 * x 0 - x 1, - x 0 + 2 * x 1 - x 2, - x 1 + 2 * x 2 - x 3,
      - x 2 + 2 * x 3 - x 4, - x 3 + 2 * x 4 - x 5 - x 7, - x 4 + 2 * x 5 - x 6,
      - x 5 + 2 * x 6, - x 4 + 2 * x 7] := by
    funext i
    fin_cases i <;> simp [E8, mulVec, dotProduct, Fin.sum_univ_eight] <;> ring
  rw [e, dotProduct, Fin.sum_univ_eight]
  simp only [Matrix.cons_val]
  ring

lemma e8_even (x : Fin 8 → ℤ) : (2 : ℤ) ∣ x ⬝ᵥ E8 *ᵥ x := by
  rw [e8_form]; exact dvd_mul_right _ _

def M : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
    1, 2, 0, 0, 0, 0, 0, 0;
    1, 2, 3, 0, 0, 0, 0, 0;
    1, 2, 3, 4, 0, 0, 0, 0;
    1, 2, 3, 4, 5, 0, 0, 0;
    1, 2, 3, 4, 5, 6, 0, 0;
    1, 2, 3, 4, 5, 6, 7, 0;
    3, 6, 9, 12, 15, 10, 5, 8]

lemma e8_det : E8.det = 1 := by
  have h1 : M.det = 40320 := by
    rw [det_of_lowerTriangular M (by
      intro i j hij
      change i < j at hij
      revert hij
      fin_cases i <;> fin_cases j <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide)))]
    rw [Fin.prod_univ_eight]
    rfl
  have h2 : (M * E8).det = 40320 := by
    rw [det_of_upperTriangular (by
      intro i j hij
      change j < i at hij
      revert hij
      fin_cases i <;> fin_cases j <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide)))]
    rw [Fin.prod_univ_eight]
    rfl
  rw [det_mul, h1] at h2
  omega

lemma e8_pos (x : Fin 8 → ℤ) (hx : x ≠ 0) : 0 < x ⬝ᵥ E8 *ᵥ x := by
  have e : 60 * (x ⬝ᵥ E8 *ᵥ x) = 30 * (2 * x 0 - x 1) ^ 2 + 10 * (3 * x 1 - 2 * x 2) ^ 2
      + 5 * (4 * x 2 - 3 * x 3) ^ 2 + 3 * (5 * x 3 - 4 * x 4) ^ 2 + 30 * (2 * x 7 - x 4) ^ 2
      + 30 * (2 * x 6 - x 5) ^ 2 + 10 * (3 * x 5 - 2 * x 4) ^ 2 + 2 * x 4 ^ 2 := by
    rw [e8_form]; ring
  by_contra hneg
  apply hx
  have a1 := sq_nonneg (2 * x 0 - x 1)
  have a2 := sq_nonneg (3 * x 1 - 2 * x 2)
  have a3 := sq_nonneg (4 * x 2 - 3 * x 3)
  have a4 := sq_nonneg (5 * x 3 - 4 * x 4)
  have a5 := sq_nonneg (2 * x 7 - x 4)
  have a6 := sq_nonneg (2 * x 6 - x 5)
  have a7 := sq_nonneg (3 * x 5 - 2 * x 4)
  have a8 := sq_nonneg (x 4)
  have b1 : 2 * x 0 - x 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b2 : 3 * x 1 - 2 * x 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b3 : 4 * x 2 - 3 * x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b4 : 5 * x 3 - 4 * x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b5 : 2 * x 7 - x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b6 : 2 * x 6 - x 5 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b7 : 3 * x 5 - 2 * x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b8 : x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  clear a1 a2 a3 a4 a5 a6 a7 a8 e hneg
  funext i
  fin_cases i <;> simp <;> omega

lemma e8_not (P : Matrix (Fin 8) (Fin 8) ℤ) : Pᵀ * P ≠ E8 := by
  intro hP
  have hd : P.det * P.det = 1 := by
    rw [← e8_det, ← hP, det_mul, det_transpose]
  have hu : IsUnit P.det := IsUnit.of_mul_eq_one _ hd
  have h := e8_even (P⁻¹ *ᵥ Pi.single 0 1)
  rw [← hP, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    mul_nonsing_inv P hu, one_mulVec, single_one_dotProduct, Pi.single_eq_same] at h
  omega

end OMA_Helpers

open Matrix OMA.S_mo_229159 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_229159.main := by
  refine ⟨fun n Q hs hd => ⟨⟨Q⁻¹ *ᵥ Q.diag, ?_⟩, wu_unique Q hs hd, fun v hv => ⟨fun h2 x => ?_, fun h i => ?_⟩,
    fun P v hv _ x => ?_⟩, ?_, e8_det, e8_pos, e8_even, ?_, by norm_num, e8_not⟩
  · rw [wu_iff Q hs, mulVec_mulVec, mul_nonsing_inv Q hd, one_mulVec]
    intro i; simp
  · have h1 := hv x
    have h3 : (2 : ℤ) ∣ x ⬝ᵥ Q *ᵥ v := dvd_dot _ _ fun i => dvd_dot _ _ h2
    omega
  · have h0 : IsWu Q 0 := fun x => by simpa using h x
    simpa using wu_unique Q hs hd v 0 hv h0 i
  · have h1 := hv (P *ᵥ x)
    have e : ∀ y, x ⬝ᵥ (Pᵀ * Q * P) *ᵥ y = (P *ᵥ x) ⬝ᵥ Q *ᵥ (P *ᵥ y) := by
      intro y
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]
    rw [e, e]; exact h1
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x; simpa using e8_even x
