import OMAStatements.S_mo_304036
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_304036

lemma pl_mul {R : Type} [CommRing R] {n : ℕ} (m g : Matrix (Fin n) (Fin n) R) (i : ℕ) (hi : i ≤ n)
    (I : Fin i → Fin n) :
    pl (m * g) i hi I = ∑ f : Fin i → Fin n, (∏ a, m (I a) (f a)) * pl g i hi f := by
  have h1 : (m * g).submatrix I (Fin.castLE hi) =
      fun a => ∑ k : Fin n, m (I a) k • (fun j => g k (Fin.castLE hi j)) := by
    funext a j
    simp [Matrix.mul_apply, Finset.sum_apply]
  have h2 := (Matrix.detRowAlternating (R := R) (n := Fin i)).toMultilinearMap.map_sum
    (fun (a : Fin i) (k : Fin n) => m (I a) k • (fun j : Fin i => g k (Fin.castLE hi j)))
  unfold pl
  rw [h1]
  refine h2.trans (Finset.sum_congr rfl fun f _ => ?_)
  exact (Matrix.detRowAlternating (R := R) (n := Fin i)).toMultilinearMap.map_smul_univ
    (fun a => m (I a) (f a)) (fun a j => g (f a) (Fin.castLE hi j))

lemma upper {R : Type} [CommRing R] {n : ℕ} (b : Matrix (Fin n) (Fin n) R)
    (H : ∀ (i : ℕ) (hi : i ≤ n), ∃ c : Rˣ, ∀ I : Fin i → Fin n,
      pl b i hi I = (c : R) * pl (1 : Matrix (Fin n) (Fin n) R) i hi I)
    (l j : Fin n) (hjl : j < l) : b l j = 0 := by
  obtain ⟨c, hc⟩ := H l.val l.2.le
  set e : Fin l.val → Fin n := Fin.castLE l.2.le with he
  have einj : Function.Injective e := Fin.castLE_injective _
  have hdet : (b.submatrix e e).det = c := by
    have := hc e
    unfold pl at this
    rw [← he, Matrix.submatrix_one _ einj, Matrix.det_one, mul_one] at this
    exact this
  let v : Fin l.val → R := fun k => b l (e k)
  have hcr : Matrix.cramer (b.submatrix e e).transpose v = 0 := by
    funext r
    rw [Matrix.cramer_transpose_apply]
    have h1 := hc (Function.update e r l)
    have h2 : pl (1 : Matrix (Fin n) (Fin n) R) l.val l.2.le (Function.update e r l) = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero r
      intro k
      have : l ≠ e k := by
        intro h
        have h3 := congrArg Fin.val h
        have h4 := k.2
        simp [he] at h3
        omega
      simp [Matrix.one_apply, ← he, this]
    rw [h2, mul_zero] at h1
    have h3 : (b.submatrix e e).updateRow r v = b.submatrix (Function.update e r l) e := by
      ext x y
      by_cases hx : x = r
      · subst hx; simp [v]
      · simp [hx]
    rw [h3]
    exact h1
  have h5 := Matrix.mulVec_cramer (b.submatrix e e).transpose v
  rw [hcr, Matrix.mulVec_zero, Matrix.det_transpose, hdet] at h5
  have h6 := congrFun h5 ⟨j.val, hjl⟩
  have h7 : (c : R) * b l j = 0 := by
    simpa [v, he] using h6.symm
  exact (Units.mul_right_eq_zero c).1 h7

end OMA_Helpers

open OMA.S_mo_304036 in
theorem OMA.solution : type_of% @OMA.S_mo_304036.main := by
  intro R _ n g h hg hh
  constructor
  · intro H
    refine ⟨h⁻¹ * g, ?_, ?_, ?_⟩
    · apply OMA_Helpers.upper
      intro i hi
      obtain ⟨c, hc⟩ := H i hi
      refine ⟨c, fun I => ?_⟩
      rw [← Matrix.nonsing_inv_mul h hh, OMA_Helpers.pl_mul, OMA_Helpers.pl_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hc f]
      ring
    · rw [Matrix.det_mul]
      exact (Matrix.isUnit_nonsing_inv_det h hh).mul hg
    · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv h hh, Matrix.one_mul]
  · rintro ⟨b, hb, hbu, rfl⟩ i hi
    have hd : b.det = ∏ k, b k k := Matrix.det_of_upperTriangular (fun l j hlj => hb l j hlj)
    have hd2 : (b.submatrix (Fin.castLE hi) (Fin.castLE hi)).det =
        ∏ k, b.submatrix (Fin.castLE hi) (Fin.castLE hi) k k := by
      apply Matrix.det_of_upperTriangular
      intro l j hlj
      have h1 : j.val < l.val := hlj
      exact hb _ _ h1
    have hu : IsUnit (b.submatrix (Fin.castLE hi) (Fin.castLE hi)).det := by
      rw [hd2]
      rw [hd] at hbu
      rw [IsUnit.prod_univ_iff] at hbu ⊢
      exact fun k => hbu _
    refine ⟨hu.unit, fun I => ?_⟩
    have hm : (h * b).submatrix I (Fin.castLE hi) =
        h.submatrix I (Fin.castLE hi) * b.submatrix (Fin.castLE hi) (Fin.castLE hi) := by
      ext a j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      symm
      refine Fintype.sum_of_injective (Fin.castLE hi) (Fin.castLE_injective hi) _ _ ?_ ?_
      · intro k hk
        rw [hb k _ ?_, mul_zero]
        by_contra hcon
        have h1 : k.val ≤ j.val := not_lt.1 hcon
        exact hk ⟨⟨k.val, lt_of_le_of_lt h1 j.2⟩, rfl⟩
      · intro k; rfl
    unfold pl
    rw [hm, Matrix.det_mul, mul_comm]
    rfl
