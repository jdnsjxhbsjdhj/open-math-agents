import OMAStatements.S_mo_364818
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_364818

theorem det_ne (k : Type*) [Field k] (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k)) : g.1.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

theorem dmul (k : Type*) [Field k] (n : ℕ)
    (g h : Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k)) :
    detVal k n (g * h) = detVal k n g + detVal k n h := by
  unfold detVal
  rw [Units.val_mul, Matrix.det_mul]
  exact HahnSeries.order_mul (det_ne k n g) (det_ne k n h)

theorem done (k : Type*) [Field k] (n : ℕ) : detVal k n 1 = 0 := by
  have := dmul k n 1 1
  rw [mul_one] at this
  omega

theorem ps_nonneg (k : Type*) [Field k] (f : PowerSeries k) (hf : psToLs k f ≠ 0) :
    0 ≤ (psToLs k f).order := by
  by_contra h
  apply hf
  rw [← HahnSeries.coeff_order_eq_zero]
  have h2 : psToLs k f = (f : LaurentSeries k) := rfl
  rw [h2] at h ⊢
  rw [PowerSeries.coeff_coe, if_pos (by omega)]

theorem incl_nonneg (k : Type*) [Field k] (n : ℕ)
    (u : Matrix.GeneralLinearGroup (Fin n) (PowerSeries k)) :
    0 ≤ detVal k n (inclGL k n u) := by
  have h : (inclGL k n u).1.det = psToLs k u.1.det := ((psToLs k).map_det u.1).symm
  have h0 := det_ne k n (inclGL k n u)
  unfold detVal
  rw [h] at h0 ⊢
  exact ps_nonneg k _ h0

theorem incl_zero (k : Type*) [Field k] (n : ℕ)
    (u : Matrix.GeneralLinearGroup (Fin n) (PowerSeries k)) :
    detVal k n (inclGL k n u) = 0 := by
  have h1 := incl_nonneg k n u
  have h2 := incl_nonneg k n u⁻¹
  have h3 := dmul k n (inclGL k n u) (inclGL k n u⁻¹)
  rw [← map_mul, mul_inv_cancel, map_one, done] at h3
  omega

theorem prod_single (k : Type*) [Field k] {ι : Type*} (s : Finset ι) (lam : ι → ℤ) :
    ∏ i ∈ s, (HahnSeries.single (lam i) (1 : k) : LaurentSeries k) =
      HahnSeries.single (∑ i ∈ s, lam i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, HahnSeries.single_mul_single, one_mul]

theorem diag (k : Type*) [Field k] (n : ℕ) (lam : Fin n → ℤ) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k),
      (∀ i j, g.1 i j = if i = j then HahnSeries.single (lam i) (1 : k) else 0) ∧
      detVal k n g = ∑ i : Fin n, lam i := by
  have hd : (Matrix.diagonal fun i => (HahnSeries.single (lam i) (1 : k) : LaurentSeries k)).det
      = HahnSeries.single (∑ i, lam i) 1 := by
    rw [Matrix.det_diagonal, prod_single]
  have hu : IsUnit (Matrix.diagonal fun i =>
      (HahnSeries.single (lam i) (1 : k) : LaurentSeries k)) := by
    rw [Matrix.isUnit_iff_isUnit_det, hd, isUnit_iff_ne_zero]
    exact HahnSeries.single_ne_zero one_ne_zero
  obtain ⟨g, hg⟩ := hu
  refine ⟨g, fun i j => ?_, ?_⟩
  · rw [hg, Matrix.diagonal_apply]
  · unfold detVal
    rw [hg, hd]
    exact HahnSeries.order_single one_ne_zero

end OMA_Helpers

open OMA_Helpers OMA.S_mo_364818 in
theorem OMA.solution : type_of% @OMA.S_mo_364818.main := by
  intro k _ n
  refine ⟨dmul k n, done k n, incl_zero k n, ?_⟩
  refine ⟨Quotient.lift (detVal k n) ?_, fun g => rfl, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨u, hu⟩ := QuotientGroup.leftRel_apply.1 hab
    have hb : b = a * inclGL k n u := by rw [hu]; group
    rw [hb, dmul, incl_zero, add_zero]
  · intro u q
    induction q using QuotientGroup.induction_on with
    | H g =>
      change detVal k n (inclGL k n u * g) = detVal k n g
      rw [dmul, incl_zero, zero_add]
  · exact fun lam => diag k n lam
  · intro hn z
    obtain ⟨g, -, hg⟩ := diag k n (Pi.single ⟨0, hn⟩ z)
    refine ⟨QuotientGroup.mk g, ?_⟩
    change detVal k n g = z
    rw [hg, Finset.sum_pi_single']
    simp
