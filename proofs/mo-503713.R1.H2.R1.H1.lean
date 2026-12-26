-- Credit: @bigdegenenergy
import OMAReductions.R_mo_503713_R1_H2_R1
import Mathlib

-- Proof of mo-503713.R1.H2.R1.H1
-- Credit: @longvvy

/-!
Proof of `mo-503713.R1.H2.R1.H1`: Lagrange degree-drop criterion over `ℚ`.

Let `R = Lagrange.interpolate Finset.univ t z`. Its degree is at most `2 * n`, and it
interpolates `z` at every node `t i`. By strong induction on `d < n`, the polynomial
`X ^ d * R` has degree at most `2 * n`, so its `(2 * n)`-th coefficient — which equals
`R.coeff (2 * n - d)` — equals the `d`-th Euler–Lagrange divided-difference sum, hence `0`.
Thus every coefficient of `R` above degree `n` vanishes, giving `R.natDegree ≤ n`.
-/

open Polynomial Finset

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1.H1 := by
  intro n t z ht hsum
  let R : Polynomial ℚ := Lagrange.interpolate Finset.univ t z
  have hRdeg_lt : R.degree < (Finset.univ : Finset (Fin (2 * n + 1))).card :=
    Lagrange.degree_interpolate_lt z ht.injOn
  have hRnat_le : R.natDegree ≤ 2 * n := by
    by_cases h0 : R = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hRdeg_lt
      simp only [Finset.card_univ, Fintype.card_fin] at hRdeg_lt
      have : R.natDegree < 2 * n + 1 := by exact_mod_cast hRdeg_lt
      omega
  have hReval : ∀ i, R.eval (t i) = z i := fun i =>
    Lagrange.eval_interpolate_at_node z ht.injOn (Finset.mem_univ i)
  have hvanish : ∀ d : ℕ, d < n → R.coeff (2 * n - d) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd
      let P : Polynomial ℚ := X ^ d * R
      have hPcoeff_gt : ∀ m : ℕ, 2 * n < m → P.coeff m = 0 := by
        intro m hm
        change (X ^ d * R).coeff m = 0
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hdm
        · by_cases hle : m - d ≤ 2 * n
          · have hsub : 2 * n - (m - d) < d := by omega
            have hlt_n : 2 * n - (m - d) < n := by omega
            have heq : 2 * n - (2 * n - (m - d)) = m - d := by omega
            rw [← heq]
            exact ih (2 * n - (m - d)) hsub hlt_n
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · rfl
      have hPnat_le : P.natDegree ≤ 2 * n :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hPcoeff_gt
      have hPdeg_lt : P.degree < (Finset.univ : Finset (Fin (2 * n + 1))).card := by
        by_cases h0 : P = 0
        · rw [h0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree h0]
          simp only [Finset.card_univ, Fintype.card_fin]
          exact_mod_cast (by omega : P.natDegree < 2 * n + 1)
      have hPeq := Lagrange.eq_interpolate (s := Finset.univ) (v := t) (f := P) ht.injOn hPdeg_lt
      have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff (2 * n)) hPeq
      rw [PretzelTriangular.coeff_interpolate_top n t (fun i => P.eval (t i)) ht] at hcoeff
      have hsum_eq :
          (∑ i : Fin (2 * n + 1), P.eval (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j)) =
          ∑ i : Fin (2 * n + 1), z i * (t i) ^ d / ∏ j ∈ Finset.univ.erase i, (t i - t j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [P, eval_mul, eval_pow, eval_X, hReval i, mul_comm]
      rw [hsum_eq, hsum d hd] at hcoeff
      change (X ^ d * R).coeff (2 * n) = 0 at hcoeff
      rw [Polynomial.coeff_X_pow_mul'] at hcoeff
      simpa [show d ≤ 2 * n by omega] using hcoeff
  refine ⟨R, ?_, hReval⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  by_cases hle : m ≤ 2 * n
  · have hd : 2 * n - m < n := by omega
    have heq : 2 * n - (2 * n - m) = m := by omega
    rw [← heq]
    exact hvanish (2 * n - m) hd
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
