import OMAStatements.S_mo_265445
import Mathlib

namespace OMA.P_mo_265445

open OMA.S_mo_265445

end OMA.P_mo_265445

open OMA.P_mo_265445 OMA.S_mo_265445 in
theorem OMA.solution : type_of% @OMA.S_mo_265445.main := by
  intro n m hA hD X k p₁ p₂
  have hD_sum :
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ((hD i - hD j) ^ 2 + (hD i + hD j) ^ 2) =
      (2 * (m : ℂ) - 2) * (2 * ∑ i : Fin m, hD i ^ 2) := by
    have hpt : ∀ i j : Fin m, (hD i - hD j) ^ 2 + (hD i + hD j) ^ 2 =
        2 * hD i ^ 2 + 2 * hD j ^ 2 := fun i j => by ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, (2 * hD i ^ 2) =
        ((m : ℂ) - 1) * (2 * ∑ i : Fin m, hD i ^ 2) := by
      have hcard : ∀ i : Fin m, ((Finset.univ.erase i).card : ℂ) = (m : ℂ) - 1 := fun i => by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hm1 : 1 ≤ m := Fin.pos i
        rw [Nat.cast_sub hm1, Nat.cast_one]
      simp_rw [Finset.sum_const, nsmul_eq_mul, hcard]
      rw [Finset.mul_sum, Finset.mul_sum]
    have h2 : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (2 * hD j ^ 2) =
        ((m : ℂ) - 1) * (2 * ∑ j : Fin m, hD j ^ 2) := by
      have hrew : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, (2 * hD j ^ 2) =
          (∑ j : Fin m, 2 * hD j ^ 2) - 2 * hD i ^ 2 := fun i => by
        have := Finset.add_sum_erase Finset.univ (fun j : Fin m => 2 * hD j ^ 2) (Finset.mem_univ i)
        exact eq_sub_of_add_eq' this
      simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [h1, h2]; ring
  refine ⟨?_, hD_sum, ?_, ?_, by norm_num, ?_⟩
  · intro htr
    have hpt : ∀ i j : Fin n, (hA i - hA j) ^ 2 =
        hA i ^ 2 + hA j ^ 2 - 2 * (hA i * hA j) := fun i j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, htr]
    simp only [mul_zero, Finset.sum_const_zero]
    ring
  · rw [hD_sum]
    have hC : ∑ i : Fin m, ((2 * hD i) ^ 2 + (-(2 * hD i)) ^ 2) =
        8 * ∑ i : Fin m, hD i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hC]; ring
  · intro htr
    have htr' : X 0 0 + X 1 1 = 0 := by rwa [Matrix.trace, Fin.sum_univ_two] at htr
    have h11 : X 1 1 = -X 0 0 := by linear_combination htr'
    rw [Matrix.trace, Fin.sum_univ_three, Matrix.trace, Fin.sum_univ_two]
    simp only [adSL2, sl2Coords, sl2Basis, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply, Matrix.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, h11]
    ring
  · have hpi : (8 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      exact_mod_cast (by positivity : (8 * Real.pi ^ 2 : ℝ) ≠ 0)
    have h1 : 2 * (Real.pi : ℂ) * Complex.I *
        ((k : ℂ) / (8 * Real.pi ^ 2) * (8 * Real.pi ^ 2 * (p₁ : ℂ))) =
        ((k * p₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hpi]; push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I *
        ((k : ℂ) / (8 * Real.pi ^ 2) * (8 * Real.pi ^ 2 * (p₂ : ℂ))) =
        ((k * p₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hpi]; push_cast; ring
    rw [h1, h2, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
