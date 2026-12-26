import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1.H2: Shift-antisymmetric splitting to square profile.

Given 2n+1 integers y_i not in {0, -1} whose monic polynomial f(u) = prod_i (u - y_i)
satisfies f(u) - f(-1 - u) = (2u + 1) * u^n * (u + 1)^n, setting x_i = 2 * y_i + 1
gives p(X) = prod_i (X + x_i) satisfying p(X) - p(-X) = 2 * X * (X^2 - 1)^n.
Comparing odd coefficients recovers esymm x (2k) = (-1)^k * C(n, k) for 1 <= k <= n,
and PretzelSigns.magnitude_conditions together with PretzelSigns.square_profile_of_equations
produce distinct odd b_i = |x_i| > 1 and Q solving Q^2 - X*(X-1)^(2n) = prod_i (b_i^2 - X).
-/

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H2
open Polynomial Finset OMA.S_mo_503713 PretzelSigns PretzelRecipPTE

private theorem comp_two_X_add_one_injective {p q : Polynomial ℤ}
    (h : p.comp (2 * X + 1) = q.comp (2 * X + 1)) : p = q := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) h
  rw [Polynomial.map_comp, Polynomial.map_comp] at hm
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
    Polynomial.map_one] at hm
  let invL : Polynomial ℚ := C (1 / 2 : ℚ) * (X - 1)
  have hcomp := congrArg (fun r : Polynomial ℚ => r.comp invL) hm
  rw [Polynomial.comp_assoc, Polynomial.comp_assoc] at hcomp
  have hid : (2 * X + 1 : Polynomial ℚ).comp invL = X := by
    dsimp [invL]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp,
      Polynomial.one_comp]
    rw [← Polynomial.C_eq_natCast, ← mul_assoc, ← map_mul]
    norm_num
  rw [hid, Polynomial.comp_X, Polynomial.comp_X] at hcomp
  exact hcomp

private theorem coeff_comp_neg_X_odd (p : Polynomial ℤ) (j : ℕ) :
    (p.comp (-X)).coeff (2 * j + 1) = -(p.coeff (2 * j + 1)) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂]
    ring
  | monomial n a =>
    rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul,
      show (-X : Polynomial ℤ) ^ n = C ((-1 : ℤ) ^ n) * X ^ n by
        rw [show (-X : Polynomial ℤ) = C (-1) * X by simp, mul_pow, ← map_pow]]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : n = 2 * j + 1
    · subst h
      simp only [ite_true]
      have hodd : (-1 : ℤ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd]
      ring
    · rw [if_neg (Ne.symm h), if_neg h]
      ring

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H2

open Polynomial in
theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro n hn y hy hf
  let x : Fin (2 * n + 1) → ℤ := fun i => 2 * y i + 1
  have hodd : ∀ i, Odd (x i) := fun i => ⟨y i, rfl⟩
  have hone : ∀ i, x i ≠ 1 := fun i => by
    have h0 := (hy i).1
    dsimp [x]
    omega
  let p : Polynomial ℤ := ∏ i : Fin (2 * n + 1), (X + C (x i))
  let fZ : Polynomial ℤ := ∏ i : Fin (2 * n + 1), (X - C (y i))
  have hp_anti : p - p.comp (-X) = 2 * X * (X ^ 2 - 1) ^ n := by
    apply OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H2.comp_two_X_add_one_injective
    rw [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp]
    have hxy : ∀ i, 2 * y i + 1 = x i := fun _ => rfl
    dsimp [p]
    rw [PretzelRecipPTE.prod_odd_comp_pos n x y hxy, PretzelRecipPTE.prod_odd_comp_neg n x y hxy,
      PretzelRecipPTE.rhs_odd_comp n]
    have hf' : fZ - fZ.comp (-1 - X) = (2 * X + 1) * X ^ n * (X + 1) ^ n := hf
    dsimp [fZ] at hf'
    linear_combination C ((2 : ℤ) ^ (2 * n + 1)) * hf'
  have hesymm : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      OMA.S_mo_503713.esymm x (2 * k) = (-1) ^ k * (n.choose k : ℤ) := by
    intro k hk1 hkn
    let j := n - k
    have hc := congrArg (fun q : Polynomial ℤ => q.coeff (2 * j + 1)) hp_anti
    rw [Polynomial.coeff_sub, OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H2.coeff_comp_neg_X_odd] at hc
    have h2R : (2 * X * (X ^ 2 - 1) ^ n : Polynomial ℤ).coeff (2 * j + 1) =
        2 * (X * (X ^ 2 - 1) ^ n : Polynomial ℤ).coeff (2 * j + 1) := by
      rw [mul_assoc, show (2 : Polynomial ℤ) = C 2 by rfl, Polynomial.coeff_C_mul]
    rw [h2R] at hc
    have hp_coeff : p.coeff (2 * j + 1) = (X * (X ^ 2 - 1) ^ n : Polynomial ℤ).coeff (2 * j + 1) := by
      linarith
    have hLHS : p.coeff (2 * j + 1) = OMA.S_mo_503713.esymm x (2 * k) := by
      have hb : 2 * j + 1 ≤ (Finset.univ : Finset (Fin (2 * n + 1))).card := by simp; omega
      have hcard : (Finset.univ : Finset (Fin (2 * n + 1))).card - (2 * j + 1) = 2 * k := by
        simp; omega
      simpa only [OMA.S_mo_503713.esymm, hcard] using
        (Finset.univ : Finset (Fin (2 * n + 1))).prod_X_add_C_coeff x hb
    have hRHS : (X * (X ^ 2 - 1) ^ n : Polynomial ℤ).coeff (2 * j + 1) =
        (-1) ^ k * (n.choose k : ℤ) := by
      have hshape : (X * (X ^ 2 - 1) ^ n : Polynomial ℤ) =
          X * Polynomial.expand ℤ 2 ((X + C (-1 : ℤ)) ^ n) := by
        simp [sub_eq_add_neg]
      rw [hshape, Polynomial.coeff_X_mul, Polynomial.coeff_expand_mul' (by decide),
        Polynomial.coeff_X_add_C_pow]
      have hsub : n - j = k := by omega
      rw [hsub, ← Nat.choose_symm (by omega : j ≤ n), hsub]
    rw [← hLHS, hp_coeff, hRHS]
  obtain ⟨hpos, hinj⟩ := PretzelSigns.magnitude_conditions hn x hodd hone hesymm
  obtain ⟨Q, hQdeg, _, hQsq⟩ := PretzelSigns.square_profile_of_equations n x hesymm
  refine ⟨fun i => |x i|, ?_, hinj, Q, hQdeg, ?_⟩
  · intro i
    refine ⟨?_, hpos i⟩
    rcases le_or_gt 0 (x i) with hp | hneg
    · simpa [abs_of_nonneg hp] using hodd i
    · simpa [abs_of_neg hneg] using (hodd i).neg
  · simpa only [sq_abs] using hQsq
