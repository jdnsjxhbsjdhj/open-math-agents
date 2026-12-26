import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Quadratic-shift single-polynomial splitting reduction for MathOverflow 503713.

This reduction eliminates all root variables, finite indexings, product equalities,
and rational reciprocal power sums from OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1.H3,
reducing it to the splitting over Q of a single monic integer polynomial perturbation
by a polynomial in X * (X + 1):
  P_G(X) = X^n * (X + 1)^(n + 1) + G(X * (X + 1))
where G in Z[X] has deg G <= n and G(0) != 0.

The reduction splits OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1.H3 into three hypotheses:
  H1: Monic integer splitting from rational splitting (Gauss / Rational Root Theorem).
  H2: Shift-antisymmetric splitting implies multiplicative-reciprocal PTE.
  H3: Existence (for every n > 2) of G in Z[X] with deg G <= n and G(0) != 0 such that
      X^n * (X + 1)^(n + 1) + G(X * (X + 1)) splits over Q.

The companion theorem `necessary` proves OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1.H3 -> H3
via Newton reciprocal power-sum uniqueness and the quadratic shift-invariant representation
theorem, certifying that the reduction is lossless.
-/

namespace PretzelQuadShift
open Polynomial Finset PretzelRecipPTE

theorem X_mul_X_add_one_comp_shift :
    ((X * (X + 1) : Polynomial ℤ).comp (-1 - X)) = X * (X + 1) := by
  simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
  ring

theorem base_poly_comp_shift (n : ℕ) :
    ((X ^ n * (X + 1) ^ (n + 1) : Polynomial ℤ).comp (-1 - X)) =
      -(X ^ (n + 1) * (X + 1) ^ n) := by
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.one_comp]
  have h1 : (-1 - X : Polynomial ℤ) ^ n = (-1 : Polynomial ℤ) ^ n * (X + 1) ^ n := by
    rw [show (-1 - X : Polynomial ℤ) = (-1) * (X + 1) by ring, mul_pow]
  have h2 : (-1 - X + 1 : Polynomial ℤ) ^ (n + 1) =
      (-1 : Polynomial ℤ) ^ (n + 1) * X ^ (n + 1) := by
    rw [show (-1 - X + 1 : Polynomial ℤ) = (-1) * X by ring, mul_pow]
  rw [h1, h2]
  have hodd : (-1 : Polynomial ℤ) ^ n * (-1 : Polynomial ℤ) ^ (n + 1) = -1 := by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul]
    norm_num
  calc
    (-1 : Polynomial ℤ) ^ n * (X + 1) ^ n * ((-1) ^ (n + 1) * X ^ (n + 1))
        = ((-1 : Polynomial ℤ) ^ n * (-1) ^ (n + 1)) * (X ^ (n + 1) * (X + 1) ^ n) := by ring
    _ = -(X ^ (n + 1) * (X + 1) ^ n) := by rw [hodd]; ring

theorem base_poly_monic (n : ℕ) :
    (X ^ n * (X + 1) ^ (n + 1) : Polynomial ℤ).Monic := by
  have hm2 : ((X + 1 : Polynomial ℤ) ^ (n + 1)).Monic := by
    rw [show (X + 1 : Polynomial ℤ) = X + C 1 by simp]
    exact (Polynomial.monic_X_add_C (1 : ℤ)).pow (n + 1)
  exact (Polynomial.monic_X_pow n).mul hm2

theorem base_poly_natDegree (n : ℕ) :
    (X ^ n * (X + 1) ^ (n + 1) : Polynomial ℤ).natDegree = 2 * n + 1 := by
  have hm1 : (X ^ n : Polynomial ℤ).Monic := Polynomial.monic_X_pow n
  have hm2 : ((X + 1 : Polynomial ℤ) ^ (n + 1)).Monic := by
    rw [show (X + 1 : Polynomial ℤ) = X + C 1 by simp]
    exact (Polynomial.monic_X_add_C (1 : ℤ)).pow (n + 1)
  rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, Polynomial.natDegree_X_pow]
  have hd2 : ((X + 1 : Polynomial ℤ) ^ (n + 1)).natDegree = n + 1 := by
    rw [show (X + 1 : Polynomial ℤ) = X + C 1 by simp,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  rw [hd2]
  omega

theorem X_mul_X_add_one_monic : (X * (X + 1) : Polynomial ℤ).Monic := by
  rw [show (X + 1 : Polynomial ℤ) = X + C 1 by simp]
  exact Polynomial.monic_X.mul (Polynomial.monic_X_add_C (1 : ℤ))

theorem X_mul_X_add_one_natDegree : (X * (X + 1) : Polynomial ℤ).natDegree = 2 := by
  have hm1 : (X : Polynomial ℤ).Monic := Polynomial.monic_X
  have hm2 : (X + 1 : Polynomial ℤ).Monic := by
    rw [show (X + 1 : Polynomial ℤ) = X + C 1 by simp]
    exact Polynomial.monic_X_add_C (1 : ℤ)
  rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, Polynomial.natDegree_X,
    show (X + 1 : Polynomial ℤ) = X + C 1 by simp, Polynomial.natDegree_X_add_C]

theorem neg_one_sub_X_natDegree : (-1 - X : Polynomial ℤ).natDegree = 1 := by
  have heq : (-1 - X : Polynomial ℤ) = C (-1 : ℤ) * X + C (-1 : ℤ) := by
    simp only [map_neg, map_one]; ring
  rw [heq]
  have h1 : (C (-1 : ℤ) * X : Polynomial ℤ).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
  have h2 : (C (-1 : ℤ) : Polynomial ℤ).natDegree = 0 := Polynomial.natDegree_C (-1 : ℤ)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]

theorem neg_one_sub_X_leadingCoeff : (-1 - X : Polynomial ℤ).leadingCoeff = -1 := by
  rw [Polynomial.leadingCoeff, neg_one_sub_X_natDegree]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_one,
    Polynomial.coeff_X]
  norm_num

theorem quad_shift_monic_and_deg (n : ℕ) (G : Polynomial ℤ) (hG : G.natDegree ≤ n) :
    (X ^ n * (X + 1) ^ (n + 1) + G.comp (X * (X + 1))).Monic ∧
    (X ^ n * (X + 1) ^ (n + 1) + G.comp (X * (X + 1))).natDegree = 2 * n + 1 := by
  have hGdeg : (G.comp (X * (X + 1))).natDegree ≤ 2 * n := by
    calc
      (G.comp (X * (X + 1))).natDegree
          = G.natDegree * (X * (X + 1) : Polynomial ℤ).natDegree := Polynomial.natDegree_comp
      _ = G.natDegree * 2 := by rw [X_mul_X_add_one_natDegree]
      _ ≤ 2 * n := by omega
  have hlt_nat : (G.comp (X * (X + 1))).natDegree < (X ^ n * (X + 1) ^ (n + 1) : Polynomial ℤ).natDegree := by
    rw [base_poly_natDegree]
    omega
  have hlt_deg : (G.comp (X * (X + 1))).degree < (X ^ n * (X + 1) ^ (n + 1) : Polynomial ℤ).degree := by
    by_cases h0 : G.comp (X * (X + 1)) = 0
    · rw [h0, Polynomial.degree_zero,
        Polynomial.degree_eq_natDegree (base_poly_monic n).ne_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0,
        Polynomial.degree_eq_natDegree (base_poly_monic n).ne_zero]
      exact_mod_cast hlt_nat
  refine ⟨(base_poly_monic n).add_of_left hlt_deg, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_nat, base_poly_natDegree]

theorem exists_comp_X_mul_X_add_one :
    ∀ (d : ℕ) (h : Polynomial ℤ), h.natDegree ≤ d → h.comp (-1 - X) = h →
      ∃ G : Polynomial ℤ, G.natDegree ≤ d / 2 ∧ G.comp (X * (X + 1)) = h := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro h hd hsym
    by_cases h0 : h = 0
    · refine ⟨0, by simp, ?_⟩
      rw [h0, Polynomial.zero_comp]
    · have hlc_eq := congrArg Polynomial.leadingCoeff hsym
      rw [Polynomial.leadingCoeff_comp (by rw [neg_one_sub_X_natDegree]; omega),
        neg_one_sub_X_leadingCoeff] at hlc_eq
      have hlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
      have hpow1 : (-1 : ℤ) ^ h.natDegree = 1 := by
        have hmul : h.leadingCoeff * ((-1 : ℤ) ^ h.natDegree - 1) = 0 := by linarith
        have hsub := (mul_eq_zero.mp hmul).resolve_left hlc_ne
        linarith
      have heven : Even h.natDegree := by
        rcases Nat.even_or_odd h.natDegree with he | ho
        · exact he
        · rw [ho.neg_one_pow] at hpow1
          omega
      obtain ⟨m, hm⟩ := heven
      have hm2 : h.natDegree = 2 * m := by omega
      let c : ℤ := h.leadingCoeff
      let T : Polynomial ℤ := C c * (X * (X + 1)) ^ m
      let h' : Polynomial ℤ := h - T
      have hT_comp : T.comp (-1 - X) = T := by
        dsimp [T]
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
          X_mul_X_add_one_comp_shift]
      have hh'_sym : h'.comp (-1 - X) = h' := by
        dsimp [h']
        rw [Polynomial.sub_comp, hsym, hT_comp]
      have hwm_monic : ((X * (X + 1) : Polynomial ℤ) ^ m).Monic :=
        X_mul_X_add_one_monic.pow m
      have hwm_deg : ((X * (X + 1) : Polynomial ℤ) ^ m).natDegree = 2 * m := by
        rw [Polynomial.natDegree_pow, X_mul_X_add_one_natDegree]
        omega
      have hT_deg : T.natDegree = 2 * m := by
        dsimp [T]
        rw [Polynomial.natDegree_C_mul hlc_ne, hwm_deg]
      have hT_coeff : T.coeff (2 * m) = c := by
        dsimp [T]
        rw [Polynomial.coeff_C_mul, ← hwm_deg, ← Polynomial.leadingCoeff,
          hwm_monic.leadingCoeff, mul_one]
      have hh_coeff : h.coeff (2 * m) = c := by
        rw [← hm2]; rfl
      by_cases hh'0 : h' = 0
      · have heq : h = T := sub_eq_zero.mp hh'0
        refine ⟨C c * X ^ m, ?_, ?_⟩
        · calc
            (C c * X ^ m : Polynomial ℤ).natDegree
                ≤ (C c : Polynomial ℤ).natDegree + (X ^ m : Polynomial ℤ).natDegree :=
                  Polynomial.natDegree_mul_le
            _ = m := by simp
            _ ≤ d / 2 := by omega
        · rw [heq]
          dsimp [T]
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      · have hh'_lt : h'.natDegree < 2 * m := by
          have hle : h'.natDegree ≤ 2 * m := by
            dsimp [h']
            exact (Polynomial.natDegree_sub_le h T).trans (max_le (by omega) (by omega))
          have hne : h'.natDegree ≠ 2 * m := by
            intro heq
            have hne0 : h'.coeff (2 * m) ≠ 0 := by
              rw [← heq]
              exact Polynomial.leadingCoeff_ne_zero.mpr hh'0
            have hzero : h'.coeff (2 * m) = 0 := by
              dsimp [h']
              rw [Polynomial.coeff_sub, hh_coeff, hT_coeff, sub_self]
            exact hne0 hzero
          omega
        obtain ⟨G', hG'deg, hG'eq⟩ := ih (2 * m - 1) (by omega) h' (by omega) hh'_sym
        refine ⟨G' + C c * X ^ m, ?_, ?_⟩
        · have hcm_deg : (C c * X ^ m : Polynomial ℤ).natDegree ≤ m := by
            calc
              (C c * X ^ m : Polynomial ℤ).natDegree
                  ≤ (C c : Polynomial ℤ).natDegree + (X ^ m : Polynomial ℤ).natDegree :=
                    Polynomial.natDegree_mul_le
              _ = m := by simp
          exact (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) (by omega))
        · rw [Polynomial.add_comp, hG'eq, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp]
          dsimp [h', T]
          ring

theorem recip_coeff_eq_of_power_sums_eq (n m : ℕ) (r s : Fin m → ℚ)
    (hpow : ∀ k : ℕ, 1 ≤ k → k < n → ∑ i : Fin m, (r i) ^ k = ∑ i : Fin m, (s i) ^ k) :
    ∀ d : ℕ, d < n →
      (∏ i : Fin m, (1 - C (r i) * X)).coeff d = (∏ i : Fin m, (1 - C (s i) * X)).coeff d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    rcases d with _ | d
    · rw [recip_coeff_zero, recip_coeff_zero]
    · have hnr := newton_coeff_identity m r d
      have hns := newton_coeff_identity m s d
      dsimp only at hnr hns
      have hsum_eq :
          ∑ k ∈ Finset.range (d + 1),
            (∏ i : Fin m, (1 - C (r i) * X)).coeff (d - k) * (∑ i : Fin m, (r i) ^ (k + 1)) =
          ∑ k ∈ Finset.range (d + 1),
            (∏ i : Fin m, (1 - C (s i) * X)).coeff (d - k) * (∑ i : Fin m, (s i) ^ (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkd : k < d + 1 := Finset.mem_range.mp hk
        rw [ih (d - k) (by omega) (by omega), hpow (k + 1) (by omega) (by omega)]
      rw [hsum_eq] at hnr
      have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hmul : ((d + 1 : ℕ) : ℚ) *
          ((∏ i : Fin m, (1 - C (r i) * X)).coeff (d + 1) -
            (∏ i : Fin m, (1 - C (s i) * X)).coeff (d + 1)) = 0 := by
        linarith
      have hsub := (mul_eq_zero.mp hmul).resolve_left hd1
      linarith

end PretzelQuadShift

namespace OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1
open Polynomial Finset PretzelRecipPTE PretzelQuadShift

/-- Monic integer splitting from rational splitting: any monic integer polynomial P of degree m
whose image in Q[X] splits over Q factors completely into m linear factors (X - C (y i)) over Z. -/
def H1 : Prop :=
  ∀ (m : ℕ) (P : Polynomial ℤ), P.Monic → P.natDegree = m →
    (P.map (Int.castRingHom ℚ)).Splits →
    ∃ y : Fin m → ℤ, P = ∏ i : Fin m, (X - C (y i))

/-- Shift-antisymmetric splitting implies multiplicative-reciprocal PTE: if f = prod_i (X - C (y i))
over 2n+1 integers y_i not in {0, -1} satisfies f - f(-1 - X) = (2X + 1) X^n (X + 1)^n, then
prod_i y_i = prod_i (y_i + 1) and all reciprocal power sums of degrees 1 .. n-1 match. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (y : Fin (2 * n + 1) → ℤ),
      (∀ i, y i ≠ 0 ∧ y i ≠ -1) →
      (∏ i : Fin (2 * n + 1), (X - C (y i)) : Polynomial ℤ) -
        (∏ i : Fin (2 * n + 1), (X - C (y i)) : Polynomial ℤ).comp (-1 - X) =
        (2 * X + 1) * X ^ n * (X + 1) ^ n →
      (∏ i : Fin (2 * n + 1), y i) = (∏ i : Fin (2 * n + 1), (y i + 1)) ∧
      ∀ k : ℕ, 1 ≤ k → k < n →
        ∑ i : Fin (2 * n + 1), ((y i : ℚ) ^ k)⁻¹ =
          ∑ i : Fin (2 * n + 1), ((-(y i + 1) : ℚ) ^ k)⁻¹

/-- Quadratic-shift perturbation splitting: for every n > 2 there exists an integer polynomial G
of degree at most n with G(0) != 0 such that X^n * (X + 1)^(n + 1) + G(X * (X + 1)) splits over Q. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ G : Polynomial ℤ, G.natDegree ≤ n ∧ G.eval 0 ≠ 0 ∧
      ((X ^ n * (X + 1) ^ (n + 1) + G.comp (X * (X + 1))).map (Int.castRingHom ℚ)).Splits

theorem main : H1 → H2 → H3 → OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 n hn
  obtain ⟨G, hGdeg, hG0, hGsplit⟩ := h3 n hn
  let P : Polynomial ℤ := X ^ n * (X + 1) ^ (n + 1) + G.comp (X * (X + 1))
  obtain ⟨hPmonic, hPdeg⟩ := quad_shift_monic_and_deg n G hGdeg
  obtain ⟨y, hy_eq⟩ := h1 (2 * n + 1) P hPmonic hPdeg hGsplit
  have hP0 : P.eval 0 = G.eval 0 := by
    dsimp [P]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp, zero_pow (by omega : n ≠ 0), zero_mul, zero_add]
  have hPm1 : P.eval (-1) = G.eval 0 := by
    dsimp [P]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    have hz : (-1 + 1 : ℤ) = 0 := by ring
    rw [hz, zero_pow (by omega : n + 1 ≠ 0), mul_zero, mul_zero, zero_add]
  have hy_ne : ∀ i, y i ≠ 0 ∧ y i ≠ -1 := by
    intro i
    constructor
    · intro h0
      have hev := congrArg (fun p : Polynomial ℤ => p.eval 0) hy_eq
      rw [hP0, Polynomial.eval_prod] at hev
      have hprod0 : (∏ j : Fin (2 * n + 1), (X - C (y j)).eval 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
      rw [hprod0] at hev
      exact hG0 hev
    · intro hm1
      have hev := congrArg (fun p : Polynomial ℤ => p.eval (-1)) hy_eq
      rw [hPm1, Polynomial.eval_prod] at hev
      have hprod0 : (∏ j : Fin (2 * n + 1), (X - C (y j)).eval (-1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hm1])
      rw [hprod0] at hev
      exact hG0 hev
  have hanti : (∏ i : Fin (2 * n + 1), (X - C (y i)) : Polynomial ℤ) -
      (∏ i : Fin (2 * n + 1), (X - C (y i)) : Polynomial ℤ).comp (-1 - X) =
      (2 * X + 1) * X ^ n * (X + 1) ^ n := by
    rw [← hy_eq]
    dsimp [P]
    rw [Polynomial.add_comp, Polynomial.comp_assoc, X_mul_X_add_one_comp_shift,
      base_poly_comp_shift]
    ring
  obtain ⟨hprod, hpow⟩ := h2 n (by omega) y hy_ne hanti
  exact ⟨y, hy_ne, hprod, hpow⟩

theorem necessary : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1.H3 → H3 := by
  intro h3 n hn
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
    rw [Polynomial.coeff_sub,
      prod_linear_comp_eq_const_mul_recip n y (fun i => (hy_ne i).2),
      prod_linear_factor_eq_const_mul_recip n y (fun i => (hy_ne i).1),
      hprod, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      recip_coeff_eq_of_power_sums_eq n (2 * n + 1) (fun i => (y i : ℚ)⁻¹)
        (fun i => (-(y i + 1) : ℚ)⁻¹) hpow' d hd]
    ring
  have hdvd_X : (X : Polynomial ℚ) ^ n ∣ DQ := X_pow_dvd_of_coeff_zero n DQ hcoeff_zero
  have hantiQ : DQ.comp (-1 - X) = -DQ := by
    dsimp [DQ]
    rw [Polynomial.sub_comp, Polynomial.comp_assoc, neg_one_sub_X_invol, Polynomial.comp_X]
    ring
  have hdvd_X1 : ((X + 1 : Polynomial ℚ) ^ n) ∣ DQ := by
    obtain ⟨q, hq⟩ := hdvd_X
    have hcomp := congrArg (fun p : Polynomial ℚ => p.comp (-1 - X)) hq
    rw [hantiQ, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
    have hneg1 : (-1 - X : Polynomial ℚ) ^ n = (-1 : Polynomial ℚ) ^ n * (X + 1) ^ n := by
      rw [show (-1 - X : Polynomial ℚ) = (-1) * (X + 1) by ring, mul_pow]
    rw [hneg1] at hcomp
    refine ⟨-((-1 : Polynomial ℚ) ^ n * q.comp (-1 - X)), ?_⟩
    linear_combination -hcomp
  have hroot_half : DQ.eval (-(1 / 2 : ℚ)) = 0 := by
    have hev := congrArg (fun p : Polynomial ℚ => p.eval (-(1 / 2 : ℚ))) hantiQ
    rw [Polynomial.eval_comp, Polynomial.eval_neg] at hev
    have hhalf : (-1 - X : Polynomial ℚ).eval (-(1 / 2 : ℚ)) = -(1 / 2 : ℚ) := by
      simp only [Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_X]
      norm_num
    rw [hhalf] at hev
    linarith
  have hdvd_2X1 : (2 * X + 1 : Polynomial ℚ) ∣ DQ := by
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_half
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
  have hdvd_G : ((2 * X + 1 : Polynomial ℚ) * X ^ n * (X + 1) ^ n) ∣ DQ := by
    have hcopG : IsCoprime (2 * X + 1 : Polynomial ℚ) (X ^ n * (X + 1) ^ n) :=
      (hcop2.symm).mul_right (hcop3.symm)
    rw [mul_assoc]
    exact hcopG.mul_dvd hdvd_2X1 (hcop1.mul_dvd hdvd_X hdvd_X1)
  let Gpoly : Polynomial ℚ := (2 * X + 1) * X ^ n * (X + 1) ^ n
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
    have hf1 : fQ.coeff (2 * n + 1) = 1 := by rw [← hfQ_deg]; exact hfQ_monic.leadingCoeff
    have hg1 : gQ.coeff (2 * n + 1) = 1 := by rw [← hgQ_deg]; exact hgQ_monic.leadingCoeff
    linarith
  have hDQ_ne : DQ ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hDQ_coeff; norm_num at hDQ_coeff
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
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at h2X1_lc; norm_num at h2X1_lc
  have hG_deg : Gpoly.natDegree = 2 * n + 1 := by
    dsimp [Gpoly]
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
  have hG_lc : Gpoly.leadingCoeff = 2 := by
    dsimp [Gpoly]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, h2X1_lc]
    have hX1m : ((X + 1 : Polynomial ℚ) ^ n).leadingCoeff = 1 :=
      ((Polynomial.monic_X_add_C (1 : ℚ)).pow n).leadingCoeff
    have hXm : ((X : Polynomial ℚ) ^ n).leadingCoeff = 1 :=
      (Polynomial.monic_X_pow n).leadingCoeff
    rw [hXm, hX1m]
    norm_num
  have hG_ne : Gpoly ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hG_lc; norm_num at hG_lc
  have hK_ne : K ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hK; exact hDQ_ne hK
  have hK_deg : K.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hK
    rw [Polynomial.natDegree_mul hG_ne hK_ne, hG_deg] at hdeg
    omega
  have hK_eq : K = C (K.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hK_deg
  have hK0 : K.coeff 0 = 1 := by
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff (2 * n + 1)) hK
    rw [hDQ_coeff, hK_eq, Polynomial.coeff_mul_C] at hc
    have hGc : Gpoly.coeff (2 * n + 1) = 2 := by rw [← hG_deg]; exact hG_lc
    rw [hGc] at hc
    linarith
  have hDZ : DZ = (2 * X + 1) * X ^ n * (X + 1) ^ n := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hmap_D, hK, hK_eq, hK0, map_one, mul_one]
    simp [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  let h : Polynomial ℤ := fZ - X ^ n * (X + 1) ^ (n + 1)
  have hh_sym : h.comp (-1 - X) = h := by
    dsimp [h]
    rw [Polynomial.sub_comp, base_poly_comp_shift]
    dsimp [DZ] at hDZ
    linear_combination -hDZ
  have hfZ_monic : fZ.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hfZ_deg : fZ.natDegree = 2 * n + 1 := by
    dsimp [fZ]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hh_deg : h.natDegree ≤ 2 * n := by
    have hle : h.natDegree ≤ 2 * n + 1 := by
      dsimp [h]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (le_of_eq hfZ_deg) (le_of_eq (base_poly_natDegree n)))
    have hc0 : h.coeff (2 * n + 1) = 0 := by
      dsimp [h]
      rw [Polynomial.coeff_sub]
      have h1 : fZ.coeff (2 * n + 1) = 1 := by rw [← hfZ_deg]; exact hfZ_monic.leadingCoeff
      have h2 : (X ^ n * (X + 1) ^ (n + 1) : Polynomial ℤ).coeff (2 * n + 1) = 1 := by
        rw [← base_poly_natDegree n]; exact (base_poly_monic n).leadingCoeff
      linarith
    by_cases hh0 : h = 0
    · rw [hh0, Polynomial.natDegree_zero]; omega
    · have hne : h.natDegree ≠ 2 * n + 1 := by
        intro heq
        have hlc : h.coeff (2 * n + 1) ≠ 0 := by
          rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hh0
        exact hlc hc0
      omega
  obtain ⟨G, hGdeg, hGeq⟩ := exists_comp_X_mul_X_add_one (2 * n) h hh_deg hh_sym
  have hGdeg' : G.natDegree ≤ n := by omega
  have hPeq : X ^ n * (X + 1) ^ (n + 1) + G.comp (X * (X + 1)) = fZ := by
    rw [hGeq]; dsimp [h]; ring
  have hG0 : G.eval 0 ≠ 0 := by
    have hev := congrArg (fun p : Polynomial ℤ => p.eval 0) hPeq
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp, zero_pow (by omega : n ≠ 0), zero_mul,
      zero_add] at hev
    rw [hev]
    dsimp [fZ]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
      exact (hy_ne i).1
  refine ⟨G, hGdeg', hG0, ?_⟩
  rw [hPeq, hmap_f]
  exact Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C (y i : ℚ)

end OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1
