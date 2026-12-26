import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Multiplicative-reciprocal Prouhet-Tarry-Escott reduction for MathOverflow 503713.

This reduction eliminates all polynomials, triangular numbers, injectivity constraints,
and divided differences from OMA.R_mo_503713_R1_H2_R1_H3_R1.H3, reducing it to a pure
system of integer product and reciprocal power-sum equations on 2n+1 integers y_i not in {0, -1}:
  prod_i y_i = prod_i (y_i + 1)
  sum_i (1 / y_i)^k = sum_i (-1 / (y_i + 1))^k   for all 1 <= k < n.

The reduction splits OMA.R_mo_503713_R1_H2_R1_H3_R1.H3 into three hypotheses:
  H1: Newton reciprocal power-sum uniqueness: matching power sums of degrees 1 .. n-1
      force reciprocal characteristic polynomials to agree in all coefficients below degree n.
  H2: Shift-antisymmetric splitting to square profile: f(u) - f(-1 - u) = (2u + 1) u^n (u + 1)^n
      for f(u) = prod_i (u - y_i) yields distinct odd b_i = |2*y_i + 1| > 1 and Q solving
      the pretzel square identity Q^2 - X*(X-1)^(2n) = prod_i (b_i^2 - X).
  H3: Existence (for every n > 2) of 2n+1 integers y_i not in {0, -1} solving the
      multiplicative-reciprocal Prouhet-Tarry-Escott system.

The companion theorem `necessary` proves that any solution to OMA.S_mo_503713.main
satisfies H3, certifying that this reduction is lossless.
-/

namespace PretzelRecipPTE
open Polynomial Finset

theorem X_pow_dvd_of_coeff_zero {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (p : Polynomial R), (∀ d : ℕ, d < n → p.coeff d = 0) → X ^ n ∣ p
  | 0, _, _ => one_dvd _
  | n + 1, p, hp => by
    have h0 : p.coeff 0 = 0 := hp 0 (Nat.zero_lt_succ n)
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
    have hq_zero : ∀ d : ℕ, d < n → q.coeff d = 0 := by
      intro d hd
      have h1 := hp (d + 1) (Nat.succ_lt_succ hd)
      rw [hq, Polynomial.coeff_X_mul] at h1
      exact h1
    obtain ⟨r, hr⟩ := X_pow_dvd_of_coeff_zero n q hq_zero
    refine ⟨r, ?_⟩
    rw [hq, hr, pow_succ']
    ring

theorem neg_one_sub_X_invol : ((-1 - X : Polynomial ℚ).comp (-1 - X)) = X := by
  simp only [Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.one_comp, Polynomial.X_comp]
  ring

theorem prod_linear_factor_eq_const_mul_recip (n : ℕ) (y : Fin (2 * n + 1) → ℤ)
    (hy : ∀ i, y i ≠ 0) :
    (∏ i : Fin (2 * n + 1), (X - C (y i : ℚ))) =
      C (-((∏ i : Fin (2 * n + 1), y i : ℤ) : ℚ)) *
        ∏ i : Fin (2 * n + 1), (1 - C ((y i : ℚ)⁻¹) * X) := by
  have hterm : ∀ i : Fin (2 * n + 1),
      (X - C (y i : ℚ)) = C (-(y i : ℚ)) * (1 - C ((y i : ℚ)⁻¹) * X) := by
    intro i
    have hne : (y i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hy i)
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ hne]
    simp only [map_neg, map_one]
    ring
  calc
    ∏ i : Fin (2 * n + 1), (X - C (y i : ℚ))
        = ∏ i : Fin (2 * n + 1), (C (-(y i : ℚ)) * (1 - C ((y i : ℚ)⁻¹) * X)) :=
          Finset.prod_congr rfl fun i _ => hterm i
    _ = (∏ i : Fin (2 * n + 1), C (-(y i : ℚ))) *
          ∏ i : Fin (2 * n + 1), (1 - C ((y i : ℚ)⁻¹) * X) :=
          Finset.prod_mul_distrib
    _ = C (-((∏ i : Fin (2 * n + 1), y i : ℤ) : ℚ)) *
          ∏ i : Fin (2 * n + 1), (1 - C ((y i : ℚ)⁻¹) * X) := by
          congr 1
          rw [← map_prod, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
          have hodd : ((-1 : ℚ) ^ (2 * n + 1)) = -1 := by
            rw [pow_succ, pow_mul]
            norm_num
          rw [hodd, neg_one_mul]
          push_cast
          rfl

theorem prod_linear_comp_eq_const_mul_recip (n : ℕ) (y : Fin (2 * n + 1) → ℤ)
    (hy : ∀ i, y i ≠ -1) :
    (∏ i : Fin (2 * n + 1), (X - C (y i : ℚ))).comp (-1 - X) =
      C (-((∏ i : Fin (2 * n + 1), (y i + 1) : ℤ) : ℚ)) *
        ∏ i : Fin (2 * n + 1), (1 - C ((-(y i + 1) : ℚ)⁻¹) * X) := by
  rw [Polynomial.prod_comp]
  have hterm : ∀ i : Fin (2 * n + 1),
      (X - C (y i : ℚ)).comp (-1 - X) =
        C (-((y i + 1 : ℤ) : ℚ)) * (1 - C ((-(y i + 1) : ℚ)⁻¹) * X) := by
    intro i
    have hne : (-((y i : ℚ) + 1)) ≠ 0 := by
      intro h
      have h1 : (y i : ℚ) = -1 := by linarith
      have h2 : y i = -1 := by exact_mod_cast h1
      exact hy i h2
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hcast : (-((y i + 1 : ℤ) : ℚ)) = -((y i : ℚ) + 1) := by push_cast; ring
    rw [hcast, mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul,
      map_neg, map_add, map_one]
    ring
  calc
    ∏ i : Fin (2 * n + 1), (X - C (y i : ℚ)).comp (-1 - X)
        = ∏ i : Fin (2 * n + 1),
            (C (-((y i + 1 : ℤ) : ℚ)) * (1 - C ((-(y i + 1) : ℚ)⁻¹) * X)) :=
          Finset.prod_congr rfl fun i _ => hterm i
    _ = (∏ i : Fin (2 * n + 1), C (-((y i + 1 : ℤ) : ℚ))) *
          ∏ i : Fin (2 * n + 1), (1 - C ((-(y i + 1) : ℚ)⁻¹) * X) :=
          Finset.prod_mul_distrib
    _ = C (-((∏ i : Fin (2 * n + 1), (y i + 1) : ℤ) : ℚ)) *
          ∏ i : Fin (2 * n + 1), (1 - C ((-(y i + 1) : ℚ)⁻¹) * X) := by
          congr 1
          rw [← map_prod, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
          have hodd : ((-1 : ℚ) ^ (2 * n + 1)) = -1 := by
            rw [pow_succ, pow_mul]
            norm_num
          rw [hodd, neg_one_mul]
          push_cast
          rfl

theorem geom_poly_mul (r : ℚ) :
    ∀ N : ℕ, (1 - C r * X) * (∑ k ∈ Finset.range N, C (r ^ k) * X ^ k) =
      1 - C (r ^ N) * X ^ N
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_poly_mul r N]
    rw [pow_succ, pow_succ, map_mul]
    ring

theorem newton_coeff_identity (m : ℕ) (r : Fin m → ℚ) (d : ℕ) :
    let P : Polynomial ℚ := ∏ i : Fin m, (1 - C (r i) * X)
    ((d + 1 : ℕ) : ℚ) * P.coeff (d + 1) +
      ∑ k ∈ Finset.range (d + 1), P.coeff (d - k) * (∑ i : Fin m, (r i) ^ (k + 1)) = 0 := by
  intro P
  let N := d + 1
  have hpoly : Polynomial.derivative P +
      P * (∑ k ∈ Finset.range N, C (∑ i : Fin m, (r i) ^ (k + 1)) * X ^ k) =
      -(X ^ N * ∑ i : Fin m,
        (∏ j ∈ Finset.univ.erase i, (1 - C (r j) * X)) * C ((r i) ^ (N + 1))) := by
    have hderiv : Polynomial.derivative P =
        ∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, (1 - C (r j) * X)) * (-C (r i)) := by
      dsimp [P]
      rw [Polynomial.derivative_prod_finset]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, Polynomial.derivative_X, mul_one, zero_add, zero_sub]
    have hterm : ∀ i : Fin m,
        P * (∑ k ∈ Finset.range N, C ((r i) ^ (k + 1)) * X ^ k) =
          (∏ j ∈ Finset.univ.erase i, (1 - C (r j) * X)) * C (r i) -
            X ^ N * ((∏ j ∈ Finset.univ.erase i, (1 - C (r j) * X)) * C ((r i) ^ (N + 1))) := by
      intro i
      have hPsplit : P = (∏ j ∈ Finset.univ.erase i, (1 - C (r j) * X)) * (1 - C (r i) * X) := by
        dsimp [P]
        rw [mul_comm]
        exact (Finset.mul_prod_erase Finset.univ (fun j => 1 - C (r j) * X) (Finset.mem_univ i)).symm
      have hsum_fac : ∑ k ∈ Finset.range N, C ((r i) ^ (k + 1)) * X ^ k =
          C (r i) * ∑ k ∈ Finset.range N, C ((r i) ^ k) * X ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ', map_mul, mul_assoc]
      rw [hPsplit, hsum_fac]
      calc
        (∏ j ∈ Finset.univ.erase i, (1 - C (r j) * X)) * (1 - C (r i) * X) *
            (C (r i) * ∑ k ∈ Finset.range N, C ((r i) ^ k) * X ^ k)
            = (∏ j ∈ Finset.univ.erase i, (1 - C (r j) * X)) * C (r i) *
                ((1 - C (r i) * X) * ∑ k ∈ Finset.range N, C ((r i) ^ k) * X ^ k) := by ring
        _ = (∏ j ∈ Finset.univ.erase i, (1 - C (r j) * X)) * C (r i) *
                (1 - C ((r i) ^ N) * X ^ N) := by rw [geom_poly_mul]
        _ = (∏ j ∈ Finset.univ.erase i, (1 - C (r j) * X)) * C (r i) -
              X ^ N * ((∏ j ∈ Finset.univ.erase i, (1 - C (r j) * X)) * C ((r i) ^ (N + 1))) := by
              rw [pow_succ' (r i) N, map_mul]; ring
    have hsum_all : P * (∑ k ∈ Finset.range N, C (∑ i : Fin m, (r i) ^ (k + 1)) * X ^ k) =
        ∑ i : Fin m, P * (∑ k ∈ Finset.range N, C ((r i) ^ (k + 1)) * X ^ k) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum, Finset.sum_mul]
    rw [hsum_all]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hderiv]
    have hneg : (∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, (1 - C (r j) * X)) * (-C (r i))) +
        (∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, (1 - C (r j) * X)) * C (r i)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => by ring
    linear_combination hneg
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff d) hpoly
  rw [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_X_pow_mul'] at hc
  have hlt : ¬ N ≤ d := by omega
  rw [if_neg hlt, neg_zero] at hc
  rw [Polynomial.coeff_derivative] at hc
  have hmulc : (P * ∑ k ∈ Finset.range N, C (∑ i : Fin m, (r i) ^ (k + 1)) * X ^ k).coeff d =
      ∑ k ∈ Finset.range N, P.coeff (d - k) * (∑ i : Fin m, (r i) ^ (k + 1)) := by
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show P * (C (∑ i : Fin m, (r i) ^ (k + 1)) * X ^ k) =
        (P * C (∑ i : Fin m, (r i) ^ (k + 1))) * X ^ k by ring]
    rw [Polynomial.coeff_mul_X_pow', if_pos hkd, Polynomial.coeff_mul_C]
  rw [hmulc] at hc
  dsimp only [N] at hc
  push_cast at hc ⊢
  linarith

theorem recip_coeff_zero (m : ℕ) (r : Fin m → ℚ) :
    (∏ i : Fin m, (1 - C (r i) * X)).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  simp

theorem neg_two_pow_odd (n : ℕ) :
    (-2 : Polynomial ℤ) ^ (2 * n + 1) = -C ((2 : ℤ) ^ (2 * n + 1)) := by
  rw [show (-2 : Polynomial ℤ) = (-1) * C 2 by simp, mul_pow, ← map_pow]
  have hodd1 : (-1 : Polynomial ℤ) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hodd1, neg_one_mul]

theorem prod_odd_comp_pos (n : ℕ) (x y : Fin (2 * n + 1) → ℤ)
    (hxy : ∀ i, 2 * y i + 1 = x i) :
    (∏ i : Fin (2 * n + 1), (X + C (x i)) : Polynomial ℤ).comp (2 * X + 1) =
      -(C ((2 : ℤ) ^ (2 * n + 1)) *
        (∏ i : Fin (2 * n + 1), (X - C (y i)) : Polynomial ℤ).comp (-1 - X)) := by
  rw [Polynomial.prod_comp, Polynomial.prod_comp]
  have hterm : ∀ i : Fin (2 * n + 1),
      (X + C (x i)).comp (2 * X + 1) = (-2 : Polynomial ℤ) * (X - C (y i)).comp (-1 - X) := by
    intro i
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [← hxy i, map_add, map_mul, map_ofNat, map_one]
    ring
  rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, neg_two_pow_odd, neg_mul]

theorem prod_odd_comp_neg (n : ℕ) (x y : Fin (2 * n + 1) → ℤ)
    (hxy : ∀ i, 2 * y i + 1 = x i) :
    (∏ i : Fin (2 * n + 1), (X + C (x i)) : Polynomial ℤ).comp (-(2 * X + 1)) =
      -(C ((2 : ℤ) ^ (2 * n + 1)) * ∏ i : Fin (2 * n + 1), (X - C (y i))) := by
  rw [Polynomial.prod_comp]
  have hterm : ∀ i : Fin (2 * n + 1),
      (X + C (x i)).comp (-(2 * X + 1)) = (-2 : Polynomial ℤ) * (X - C (y i)) := by
    intro i
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [← hxy i, map_add, map_mul, map_ofNat, map_one]
    ring
  rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, neg_two_pow_odd, neg_mul]

theorem rhs_odd_comp (n : ℕ) :
    (2 * X * (X ^ 2 - 1) ^ n : Polynomial ℤ).comp (2 * X + 1) =
      C ((2 : ℤ) ^ (2 * n + 1)) * ((2 * X + 1) * X ^ n * (X + 1) ^ n) := by
  simp only [Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp, Polynomial.pow_comp,
    Polynomial.sub_comp, Polynomial.one_comp]
  have hsq : (2 * X + 1 : Polynomial ℤ) ^ 2 - 1 = 4 * (X * (X + 1)) := by ring
  rw [hsq, mul_pow, mul_pow]
  have h4 : (4 : Polynomial ℤ) ^ n = C ((2 : ℤ) ^ (2 * n)) := by
    rw [show (4 : Polynomial ℤ) = C (2 ^ 2) by norm_num, ← map_pow, ← pow_mul]
  rw [h4, pow_succ, map_mul, show C (2 : ℤ) = (2 : Polynomial ℤ) by rfl]
  ring

theorem power_sums_eq_of_recip_coeff_eq (n m : ℕ) (r s : Fin m → ℚ)
    (hcoeff : ∀ d : ℕ, d < n →
      (∏ i : Fin m, (1 - C (r i) * X)).coeff d = (∏ i : Fin m, (1 - C (s i) * X)).coeff d) :
    ∀ k : ℕ, 1 ≤ k → k < n → ∑ i : Fin m, (r i) ^ k = ∑ i : Fin m, (s i) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1 hkn
    have hnr := newton_coeff_identity m r (k - 1)
    have hns := newton_coeff_identity m s (k - 1)
    dsimp only at hnr hns
    rw [Finset.sum_range_succ, Nat.sub_self, recip_coeff_zero, one_mul] at hnr hns
    have hk1eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [hk1eq] at hnr hns
    have hsum_eq :
        ∑ j ∈ Finset.range (k - 1),
          (∏ i : Fin m, (1 - C (r i) * X)).coeff (k - 1 - j) * (∑ i : Fin m, (r i) ^ (j + 1)) =
        ∑ j ∈ Finset.range (k - 1),
          (∏ i : Fin m, (1 - C (s i) * X)).coeff (k - 1 - j) * (∑ i : Fin m, (s i) ^ (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k - 1 := Finset.mem_range.mp hj
      rw [hcoeff (k - 1 - j) (by omega), ih (j + 1) (by omega) (by omega) (by omega)]
    rw [hcoeff k hkn, hsum_eq] at hnr
    linarith

end PretzelRecipPTE

namespace OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1
open Polynomial Finset PretzelSigns PretzelRecipPTE

/-- Newton reciprocal power-sum uniqueness: if two finite families of rationals have
matching power sums of degrees 1 through n - 1, then their reciprocal characteristic
polynomials agree in all coefficients of degree strictly less than n. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (r s : Fin m → ℚ),
    (∀ k : ℕ, 1 ≤ k → k < n → ∑ i : Fin m, (r i) ^ k = ∑ i : Fin m, (s i) ^ k) →
    ∀ d : ℕ, d < n →
      (∏ i : Fin m, (1 - C (r i) * X)).coeff d = (∏ i : Fin m, (1 - C (s i) * X)).coeff d

/-- Shift-antisymmetric splitting to square profile: if f(u) = prod_i (u - y_i) over
2n+1 integers y_i not in {0, -1} satisfies f(u) - f(-1 - u) = (2*u + 1) * u^n * (u + 1)^n,
then there exist distinct odd b_i > 1 and an integer polynomial Q of degree at most n
solving the pretzel square identity. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (y : Fin (2 * n + 1) → ℤ),
      (∀ i, y i ≠ 0 ∧ y i ≠ -1) →
      (∏ i : Fin (2 * n + 1), (X - C (y i)) : Polynomial ℤ) -
        (∏ i : Fin (2 * n + 1), (X - C (y i)) : Polynomial ℤ).comp (-1 - X) =
        (2 * X + 1) * X ^ n * (X + 1) ^ n →
      ∃ b : Fin (2 * n + 1) → ℤ, (∀ i, Odd (b i) ∧ 1 < b i) ∧
        Function.Injective b ∧ ∃ Q : Polynomial ℤ, Q.natDegree ≤ n ∧
        Q ^ 2 - X * (X - 1) ^ (2 * n) = ∏ i : Fin (2 * n + 1), (C ((b i) ^ 2) - X)

/-- Multiplicative-reciprocal Prouhet-Tarry-Escott existence: for every n > 2 there exist
2n+1 integers y_i not in {0, -1} with equal products prod_i y_i = prod_i (y_i + 1) and
matching reciprocal power sums sum_i (1/y_i)^k = sum_i (-1/(y_i + 1))^k for 1 <= k < n. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ y : Fin (2 * n + 1) → ℤ,
      (∀ i, y i ≠ 0 ∧ y i ≠ -1) ∧
      (∏ i : Fin (2 * n + 1), y i) = (∏ i : Fin (2 * n + 1), (y i + 1)) ∧
      ∀ k : ℕ, 1 ≤ k → k < n →
        ∑ i : Fin (2 * n + 1), ((y i : ℚ) ^ k)⁻¹ =
          ∑ i : Fin (2 * n + 1), ((-(y i + 1) : ℚ) ^ k)⁻¹

theorem main : H1 → H2 → H3 → OMA.R_mo_503713_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3
  have hR1H2 : OMA.R_mo_503713_R1.H2 := by
    intro n hn
    obtain ⟨y, hy_ne, hprod, hpow⟩ := h3 n hn
    let fZ : Polynomial ℤ := ∏ i : Fin (2 * n + 1), (X - C (y i))
    let DZ : Polynomial ℤ := fZ - fZ.comp (-1 - X)
    let fQ : Polynomial ℚ := ∏ i : Fin (2 * n + 1), (X - C (y i : ℚ))
    let DQ : Polynomial ℚ := fQ - fQ.comp (-1 - X)
    have hmap_f : fZ.map (Int.castRingHom ℚ) = fQ := by
      dsimp [fZ, fQ]
      simp [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X]
    have hmap_D : DZ.map (Int.castRingHom ℚ) = DQ := by
      dsimp [DZ, DQ]
      rw [Polynomial.map_sub, Polynomial.map_comp, hmap_f]
      simp [Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_X]
    have hpow' : ∀ k : ℕ, 1 ≤ k → k < n →
        ∑ i : Fin (2 * n + 1), ((y i : ℚ)⁻¹) ^ k =
          ∑ i : Fin (2 * n + 1), ((-(y i + 1) : ℚ)⁻¹) ^ k := by
      intro k hk1 hkn
      have h := hpow k hk1 hkn
      simpa only [inv_pow] using h
    have hcoeff_zero : ∀ d : ℕ, d < n → DQ.coeff d = 0 := by
      intro d hd
      dsimp [DQ, fQ]
      rw [Polynomial.coeff_sub]
      rw [prod_linear_comp_eq_const_mul_recip n y (fun i => (hy_ne i).2)]
      rw [prod_linear_factor_eq_const_mul_recip n y (fun i => (hy_ne i).1)]
      rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      rw [h1 n (2 * n + 1) (fun i => (y i : ℚ)⁻¹) (fun i => (-(y i + 1) : ℚ)⁻¹) hpow' d hd]
      ring
    have hdvd_X : (X : Polynomial ℚ) ^ n ∣ DQ := X_pow_dvd_of_coeff_zero n DQ hcoeff_zero
    have hanti : DQ.comp (-1 - X) = -DQ := by
      dsimp [DQ]
      rw [Polynomial.sub_comp, Polynomial.comp_assoc, neg_one_sub_X_invol, Polynomial.comp_X]
      ring
    have hdvd_X1 : ((X + 1 : Polynomial ℚ) ^ n) ∣ DQ := by
      obtain ⟨q, hq⟩ := hdvd_X
      have hcomp := congrArg (fun p : Polynomial ℚ => p.comp (-1 - X)) hq
      rw [hanti, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
      have hneg1 : (-1 - X : Polynomial ℚ) ^ n = (-1 : Polynomial ℚ) ^ n * (X + 1) ^ n := by
        rw [show (-1 - X : Polynomial ℚ) = (-1) * (X + 1) by ring, mul_pow]
      rw [hneg1] at hcomp
      refine ⟨-((-1 : Polynomial ℚ) ^ n * q.comp (-1 - X)), ?_⟩
      linear_combination -hcomp
    have hroot_half : DQ.eval (-(1 / 2 : ℚ)) = 0 := by
      have hev := congrArg (fun p : Polynomial ℚ => p.eval (-(1 / 2 : ℚ))) hanti
      rw [Polynomial.eval_comp, Polynomial.eval_neg] at hev
      have hhalf : (-1 - X : Polynomial ℚ).eval (-(1 / 2 : ℚ)) = -(1 / 2 : ℚ) := by
        simp only [Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_X]
        norm_num
      rw [hhalf] at hev
      linarith
    have hdvd_2X1 : (2 * X + 1 : Polynomial ℚ) ∣ DQ := by
      have h1' : (X - C (-(1 / 2 : ℚ))) ∣ DQ := Polynomial.dvd_iff_isRoot.mpr hroot_half
      obtain ⟨q, hq⟩ := h1'
      refine ⟨C (1 / 2 : ℚ) * q, ?_⟩
      have hlin : (2 * X + 1 : Polynomial ℚ) * C (1 / 2 : ℚ) = X - C (-(1 / 2 : ℚ)) := by
        rw [add_mul, one_mul, map_neg, sub_neg_eq_add]
        congr 1
        rw [show (2 : Polynomial ℚ) = C 2 by rfl, mul_assoc, mul_comm X (C (1 / 2 : ℚ)),
          ← mul_assoc, ← map_mul]
        norm_num
      rw [← mul_assoc, hlin, ← hq]
    have hcop1 : IsCoprime ((X : Polynomial ℚ) ^ n) ((X + 1 : Polynomial ℚ) ^ n) :=
      IsCoprime.pow (⟨-1, 1, by ring⟩ : IsCoprime (X : Polynomial ℚ) (X + 1))
    have hcop2 : IsCoprime ((X : Polynomial ℚ) ^ n) (2 * X + 1 : Polynomial ℚ) :=
      IsCoprime.pow_left (⟨-2, 1, by ring⟩ : IsCoprime (X : Polynomial ℚ) (2 * X + 1))
    have hcop3 : IsCoprime ((X + 1 : Polynomial ℚ) ^ n) (2 * X + 1 : Polynomial ℚ) :=
      IsCoprime.pow_left (⟨2, -1, by ring⟩ : IsCoprime (X + 1 : Polynomial ℚ) (2 * X + 1))
    have hdvd_XX1 : ((X : Polynomial ℚ) ^ n * (X + 1) ^ n) ∣ DQ :=
      hcop1.mul_dvd hdvd_X hdvd_X1
    have hdvd_G : ((2 * X + 1 : Polynomial ℚ) * X ^ n * (X + 1) ^ n) ∣ DQ := by
      have hcopG : IsCoprime (2 * X + 1 : Polynomial ℚ) (X ^ n * (X + 1) ^ n) :=
        (hcop2.symm).mul_right (hcop3.symm)
      rw [mul_assoc]
      exact hcopG.mul_dvd hdvd_2X1 hdvd_XX1
    let G : Polynomial ℚ := (2 * X + 1) * X ^ n * (X + 1) ^ n
    obtain ⟨K, hK⟩ := hdvd_G
    have hfQ_monic : fQ.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    have hfQ_deg : fQ.natDegree = 2 * n + 1 := by
      dsimp [fQ]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
      simp_rw [Polynomial.natDegree_X_sub_C]
      simp
    have hfQ_comp_eq : fQ.comp (-1 - X) = -∏ i : Fin (2 * n + 1), (X + C ((y i : ℚ) + 1)) := by
      dsimp [fQ]
      rw [Polynomial.prod_comp]
      have hterm : ∀ i : Fin (2 * n + 1),
          (X - C (y i : ℚ)).comp (-1 - X) = -(X + C ((y i : ℚ) + 1)) := by
        intro i
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_one]
        ring
      calc
        ∏ i : Fin (2 * n + 1), (X - C (y i : ℚ)).comp (-1 - X)
            = ∏ i : Fin (2 * n + 1), -(X + C ((y i : ℚ) + 1)) :=
              Finset.prod_congr rfl fun i _ => hterm i
        _ = (-1 : Polynomial ℚ) ^ (2 * n + 1) * ∏ i : Fin (2 * n + 1), (X + C ((y i : ℚ) + 1)) := by
              rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
        _ = -∏ i : Fin (2 * n + 1), (X + C ((y i : ℚ) + 1)) := by
              have hodd : ((-1 : Polynomial ℚ) ^ (2 * n + 1)) = -1 := by
                rw [pow_succ, pow_mul]; norm_num
              rw [hodd, neg_one_mul]
    let gQ : Polynomial ℚ := ∏ i : Fin (2 * n + 1), (X + C ((y i : ℚ) + 1))
    have hgQ_monic : gQ.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _
    have hgQ_deg : gQ.natDegree = 2 * n + 1 := by
      dsimp [gQ]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _]
      simp_rw [Polynomial.natDegree_X_add_C]
      simp
    have hDQ_eq : DQ = fQ + gQ := by
      dsimp [DQ]
      rw [hfQ_comp_eq, sub_neg_eq_add]
    have hDQ_coeff : DQ.coeff (2 * n + 1) = 2 := by
      rw [hDQ_eq, Polynomial.coeff_add]
      have hf1 : fQ.coeff (2 * n + 1) = 1 := by
        rw [← hfQ_deg]; exact hfQ_monic.leadingCoeff
      have hg1 : gQ.coeff (2 * n + 1) = 1 := by
        rw [← hgQ_deg]; exact hgQ_monic.leadingCoeff
      linarith
    have hDQ_ne : DQ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hDQ_coeff
      norm_num at hDQ_coeff
    have hDQ_deg_le : DQ.natDegree ≤ 2 * n + 1 := by
      rw [hDQ_eq]
      exact (Polynomial.natDegree_add_le fQ gQ).trans (max_le (le_of_eq hfQ_deg) (le_of_eq hgQ_deg))
    have h2X1_c1 : (2 * X + 1 : Polynomial ℚ).coeff 1 = 2 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by decide), add_zero,
        show (2 : Polynomial ℚ) = C 2 by rfl, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        if_pos rfl, mul_one]
    have h2X1_deg : (2 * X + 1 : Polynomial ℚ).natDegree = 1 := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega), add_zero,
          show (2 : Polynomial ℚ) = C 2 by rfl, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          if_neg (by omega), mul_zero]
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [h2X1_c1]; norm_num)
    have h2X1_lc : (2 * X + 1 : Polynomial ℚ).leadingCoeff = 2 := by
      rw [Polynomial.leadingCoeff, h2X1_deg, h2X1_c1]
    have h2X1_ne : (2 * X + 1 : Polynomial ℚ) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at h2X1_lc
      norm_num at h2X1_lc
    have hG_deg : G.natDegree = 2 * n + 1 := by
      dsimp [G]
      have hXn_ne : (X : Polynomial ℚ) ^ n ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
      have hX1n_ne : (X + 1 : Polynomial ℚ) ^ n ≠ 0 :=
        ((Polynomial.monic_X_add_C (1 : ℚ)).pow n).ne_zero
      rw [Polynomial.natDegree_mul (mul_ne_zero h2X1_ne hXn_ne) hX1n_ne,
        Polynomial.natDegree_mul h2X1_ne hXn_ne, h2X1_deg, Polynomial.natDegree_X_pow]
      have hX1 : ((X + 1 : Polynomial ℚ) ^ n).natDegree = n := by
        rw [Polynomial.natDegree_pow, show (X + 1 : Polynomial ℚ) = X + C 1 by simp,
          Polynomial.natDegree_X_add_C, mul_one]
      rw [hX1]
      omega
    have hG_lc : G.leadingCoeff = 2 := by
      dsimp [G]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, h2X1_lc]
      have hX1m : ((X + 1 : Polynomial ℚ) ^ n).leadingCoeff = 1 :=
        ((Polynomial.monic_X_add_C (1 : ℚ)).pow n).leadingCoeff
      have hXm : ((X : Polynomial ℚ) ^ n).leadingCoeff = 1 :=
        (Polynomial.monic_X_pow n).leadingCoeff
      rw [hXm, hX1m]
      norm_num
    have hG_ne : G ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hG_lc
      norm_num at hG_lc
    have hK_ne : K ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hK
      exact hDQ_ne hK
    have hK_deg : K.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hK
      rw [Polynomial.natDegree_mul hG_ne hK_ne, hG_deg] at hdeg
      omega
    have hK_eq : K = C (K.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hK_deg
    have hK0 : K.coeff 0 = 1 := by
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff (2 * n + 1)) hK
      rw [hDQ_coeff, hK_eq, Polynomial.coeff_mul_C] at hc
      have hGc : G.coeff (2 * n + 1) = 2 := by
        rw [← hG_deg]; exact hG_lc
      rw [hGc] at hc
      linarith
    have hDQ_G : DQ = G := by
      rw [hK, hK_eq, hK0, map_one, mul_one]
    have hDZ : DZ = (2 * X + 1) * X ^ n * (X + 1) ^ n := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [hmap_D, hDQ_G]
      dsimp [G]
      simp [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
    exact h2 n (by omega) y hy_ne hDZ
  exact OMA.R_mo_503713_R1_H2_R1_H3_R1.necessary hR1H2

theorem necessary : type_of% @OMA.S_mo_503713.main → H3 := by
  intro h n hn
  obtain ⟨x, hodd, hone, hesymm⟩ := h n hn
  obtain ⟨hpos, _⟩ := PretzelSigns.magnitude_conditions (by omega : 0 < n) x hodd hone hesymm
  obtain ⟨Q, _, hform, _⟩ := PretzelSigns.square_profile_of_equations n x hesymm
  let y : Fin (2 * n + 1) → ℤ := fun i => (x i - 1) / 2
  have hy_eq : ∀ i, 2 * y i + 1 = x i := by
    intro i
    obtain ⟨k, hk⟩ := hodd i
    dsimp [y]
    omega
  have hy_ne : ∀ i, y i ≠ 0 ∧ y i ≠ -1 := by
    intro i
    have h1 := hpos i
    have h2 := hy_eq i
    rw [lt_abs] at h1
    omega
  have hp_anti : (∏ i : Fin (2 * n + 1), (X + C (x i)) : Polynomial ℤ) -
      (∏ i : Fin (2 * n + 1), (X + C (x i)) : Polynomial ℤ).comp (-X) =
      2 * X * (X ^ 2 - 1) ^ n := by
    have heven : (Polynomial.expand ℤ 2 Q).comp (-X) = Polynomial.expand ℤ 2 Q := by
      rw [Polynomial.expand_eq_comp_X_pow, Polynomial.comp_assoc, Polynomial.pow_comp,
        Polynomial.X_comp, neg_sq]
    have hcomp := congrArg (fun p : Polynomial ℤ => p.comp (-X)) hform
    rw [Polynomial.add_comp, heven] at hcomp
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, neg_sq] at hcomp
    rw [hcomp, hform]
    ring
  let fZ : Polynomial ℤ := ∏ i : Fin (2 * n + 1), (X - C (y i))
  have hf_anti : fZ - fZ.comp (-1 - X) = (2 * X + 1) * X ^ n * (X + 1) ^ n := by
    have hsub := congrArg (fun p : Polynomial ℤ => p.comp (2 * X + 1)) hp_anti
    rw [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp] at hsub
    rw [prod_odd_comp_pos n x y hy_eq, prod_odd_comp_neg n x y hy_eq, rhs_odd_comp n] at hsub
    have hmul : C ((2 : ℤ) ^ (2 * n + 1)) * (fZ - fZ.comp (-1 - X)) =
        C ((2 : ℤ) ^ (2 * n + 1)) * ((2 * X + 1) * X ^ n * (X + 1) ^ n) := by
      dsimp [fZ]
      linear_combination hsub
    have h2ne : (C ((2 : ℤ) ^ (2 * n + 1)) : Polynomial ℤ) ≠ 0 := by
      rw [ne_eq, Polynomial.C_eq_zero]
      positivity
    exact mul_left_cancel₀ h2ne hmul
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
    rw [show (-1 - 0 : ℤ) = -1 by ring, hev1, hev2] at hev
    linarith
  refine ⟨y, hy_ne, hprod, ?_⟩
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

end OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1
