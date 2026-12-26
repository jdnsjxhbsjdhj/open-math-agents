import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2
open Polynomial Finset PretzelRecipPTE

theorem shift_antisymm_implies_recip_pte :
    OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n hn y hy_ne hf_anti
  let fZ : Polynomial ℤ := ∏ i : Fin (2 * n + 1), (X - C (y i))
  have hprod : (∏ i : Fin (2 * n + 1), y i) = (∏ i : Fin (2 * n + 1), (y i + 1)) := by
    have hev := congrArg (fun p : Polynomial ℤ => p.eval 0) hf_anti
    have h0n : (0 : ℤ) ^ n = 0 := zero_pow (by omega)
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_neg, h0n, mul_zero, zero_mul] at hev
    have hev1 : fZ.eval 0 = -(∏ i : Fin (2 * n + 1), y i) := by
      dsimp [fZ]
      rw [Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
        Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      have hodd1 : (-1 : ℤ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd1, neg_one_mul]
    have hev2 : fZ.eval (-1) = -(∏ i : Fin (2 * n + 1), (y i + 1)) := by
      dsimp [fZ]
      rw [Polynomial.eval_prod]
      have ht : ∀ i : Fin (2 * n + 1), (X - C (y i)).eval (-1) = -(y i + 1) := by
        intro i
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [Finset.prod_congr rfl fun i _ => ht i]
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      have hodd1 : (-1 : ℤ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd1, neg_one_mul]
    change fZ.eval 0 - fZ.eval (-1 - 0) = 0 at hev
    rw [show (-1 - 0 : ℤ) = -1 by ring, hev1, hev2] at hev
    linarith
  refine ⟨hprod, ?_⟩
  let r : Fin (2 * n + 1) → ℚ := fun i => (y i : ℚ)⁻¹
  let s : Fin (2 * n + 1) → ℚ := fun i => (-(y i + 1) : ℚ)⁻¹
  have hPQ_coeff : ∀ d : ℕ, d < n →
      (∏ i : Fin (2 * n + 1), (1 - C (r i) * X)).coeff d =
        (∏ i : Fin (2 * n + 1), (1 - C (s i) * X)).coeff d := by
    intro d hd
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hf_anti
    have hfQ : fZ.map (Int.castRingHom ℚ) = ∏ i : Fin (2 * n + 1), (X - C (y i : ℚ)) := by
      dsimp [fZ]
      simp [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X]
    change (fZ - fZ.comp (-1 - X)).map (Int.castRingHom ℚ) =
      ((2 * X + 1) * X ^ n * (X + 1) ^ n).map (Int.castRingHom ℚ) at hmap
    rw [Polynomial.map_sub, Polynomial.map_comp, hfQ] at hmap
    simp only [Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_add, Polynomial.map_ofNat, Polynomial.map_pow] at hmap
    rw [prod_linear_comp_eq_const_mul_recip n y (fun i => (hy_ne i).2),
      prod_linear_factor_eq_const_mul_recip n y (fun i => (hy_ne i).1), hprod] at hmap
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff d) hmap
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hc
    have hR0 : (((2 * X + 1 : Polynomial ℚ) * X ^ n * (X + 1) ^ n).coeff d) = 0 := by
      rw [show (2 * X + 1 : Polynomial ℚ) * X ^ n * (X + 1) ^ n =
          X ^ n * ((2 * X + 1) * (X + 1) ^ n) by ring]
      rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    rw [hR0] at hc
    have hprod_ne : (-((∏ i : Fin (2 * n + 1), (y i + 1) : ℤ) : ℚ)) ≠ 0 := by
      rw [neg_ne_zero, Int.cast_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by have := (hy_ne i).2; omega
    have hmul0 : (-((∏ i : Fin (2 * n + 1), (y i + 1) : ℤ) : ℚ)) *
        ((∏ i : Fin (2 * n + 1), (1 - C (r i) * X)).coeff d -
          (∏ i : Fin (2 * n + 1), (1 - C (s i) * X)).coeff d) = 0 := by
      dsimp [r, s]
      linarith
    have hsub0 := (mul_eq_zero.mp hmul0).resolve_left hprod_ne
    linarith
  intro k hk1 hkn
  have h := power_sums_eq_of_recip_coeff_eq n (2 * n + 1) r s hPQ_coeff k hk1 hkn
  simpa only [r, s, inv_pow] using h

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2.shift_antisymm_implies_recip_pte
