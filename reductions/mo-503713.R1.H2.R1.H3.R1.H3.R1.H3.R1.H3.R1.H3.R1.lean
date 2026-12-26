import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Polynomial-free Cauchy-kernel unit-sum reduction for MathOverflow 503713.

This reduction completely eliminates polynomials, monicity, degree bounds, rational
splitting, and anchor-product polynomial equations from
OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3.

Given n anchors a_0, ..., a_{n-1} not in {0, -1} with pairwise distinct quadratic values
q_i = a_i * (a_i + 1), define the rational partial-fraction weights
  w_i = q_i^n / prod_{j != i} (q_i - q_j).
Every monic degree-(n + 1) polynomial H satisfying the n anchor-product equations
  H(a_i) * prod_{j != i} (a_i + a_j + 1) = q_i^n
has the unique partial-fraction representation
  H(X) = (X - c) * prod_i (X - a_i) + sum_i w_i * prod_{j != i} (X - a_j).
Its roots r_0, ..., r_n are therefore characterized by taking the same value c under the
rational pencil x + sum_i w_i / (x - a_i), which is equivalent to the symmetric
bilinear Cauchy-kernel unit-sum equations
  sum_i w_i / ((r_k - a_i) * (r_l - a_i)) = 1    (for all k != l).

This reduction splits OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 into three hypotheses:
  H1: Partial-fraction anchor-interpolation degree bound, anchor evaluation, and pencil identity.
  H2: Bilinear Cauchy-kernel unit-sum implies equal rational pencil level, and monic root-product
      uniqueness over Q.
  H3: Pure polynomial-free Cauchy-kernel unit-sum existence for every n > 2.

The companion theorem necessary proves that any solution to the quadratic-shift formulation
satisfies H3 (given H1), certifying that the reduction is lossless.
-/

namespace OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
open Polynomial Finset PretzelQuadShift PretzelAnchor

/-- Partial-fraction anchor-interpolation theorem: for any n > 0 and n anchors with pairwise
distinct quadratic values a_i * (a_i + 1), the rational numerator polynomial
L(X) = sum_i w_i * prod_{j != i} (X - a_j) has degree strictly less than n, solves the n
anchor-product equations over Q, and satisfies the rational pencil evaluation identity away
from the anchors. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (a : Fin n → ℤ), Function.Injective (fun i => a i * (a i + 1)) →
      let w : Fin n → ℚ := fun i =>
        ((a i * (a i + 1) : ℤ) : ℚ) ^ n /
          ∏ j ∈ Finset.univ.erase i,
            (((a i * (a i + 1) : ℤ) : ℚ) - ((a j * (a j + 1) : ℤ) : ℚ))
      let L : Polynomial ℚ :=
        ∑ i : Fin n, C (w i) * ∏ j ∈ Finset.univ.erase i, (X - C (a j : ℚ))
      L.natDegree < n ∧
      (∀ i : Fin n,
        L.eval (a i : ℚ) *
          (∏ j ∈ Finset.univ.erase i, ((a i + a j + 1 : ℤ) : ℚ)) =
          ((a i * (a i + 1) : ℤ) : ℚ) ^ n) ∧
      (∀ (c x : ℚ), (∀ i : Fin n, x ≠ (a i : ℚ)) →
        ((X - C c) * (∏ i : Fin n, (X - C (a i : ℚ))) + L).eval x =
          (∏ i : Fin n, (x - (a i : ℚ))) *
            (x - c + ∑ i : Fin n, w i / (x - (a i : ℚ))))

/-- Bilinear Cauchy-kernel to equal-level and monic root-product uniqueness: given pairwise
distinct integer points r_0, ..., r_n disjoint from a_0, ..., a_{n-1}, the bilinear unit-sum
equations force a common rational pencil level c, and any monic degree-(n + 1) rational
polynomial vanishing at all r_k equals prod_k (X - r_k). -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (a : Fin n → ℤ) (w : Fin n → ℚ) (r : Fin (n + 1) → ℤ),
      Function.Injective r →
      (∀ (k : Fin (n + 1)) (i : Fin n), r k ≠ a i) →
      ((∀ (k l : Fin (n + 1)), k ≠ l →
          ∑ i : Fin n,
            w i / (((r k : ℚ) - (a i : ℚ)) * ((r l : ℚ) - (a i : ℚ))) = 1) →
        ∃ c : ℚ, ∀ k : Fin (n + 1),
          (r k : ℚ) + ∑ i : Fin n, w i / ((r k : ℚ) - (a i : ℚ)) = c) ∧
      (∀ P : Polynomial ℚ, P.Monic → P.natDegree = n + 1 →
        (∀ k : Fin (n + 1), P.eval (r k : ℚ) = 0) →
        P = ∏ k : Fin (n + 1), (X - C (r k : ℚ)))

/-- Pure polynomial-free Cauchy-kernel unit-sum existence: for every n > 2 there exist n integer
anchors a_i not in {0, -1} with pairwise distinct a_i * (a_i + 1) and n + 1 pairwise distinct
integers r_k not in {0, -1} disjoint from a_i solving the bilinear Cauchy-kernel unit-sum
equations. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ (a : Fin n → ℤ) (r : Fin (n + 1) → ℤ),
      (∀ i : Fin n, a i ≠ 0 ∧ a i ≠ -1) ∧
      Function.Injective (fun i => a i * (a i + 1)) ∧
      (∀ k : Fin (n + 1), r k ≠ 0 ∧ r k ≠ -1) ∧
      Function.Injective r ∧
      (∀ (k : Fin (n + 1)) (i : Fin n), r k ≠ a i) ∧
      ∀ (k l : Fin (n + 1)), k ≠ l →
        ∑ i : Fin n,
          (((a i * (a i + 1) : ℤ) : ℚ) ^ n /
            ∏ j ∈ Finset.univ.erase i,
              (((a i * (a i + 1) : ℤ) : ℚ) - ((a j * (a j + 1) : ℤ) : ℚ))) /
            (((r k : ℚ) - (a i : ℚ)) * ((r l : ℚ) - (a i : ℚ))) = 1

theorem main : H1 → H2 → H3 → OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 n hn
  obtain ⟨a, r, ha_ne, ha_inj, hr_ne, hr_inj, hdisj, hunit⟩ := h3 n hn
  let w : Fin n → ℚ := fun i =>
    ((a i * (a i + 1) : ℤ) : ℚ) ^ n /
      ∏ j ∈ Finset.univ.erase i,
        (((a i * (a i + 1) : ℤ) : ℚ) - ((a j * (a j + 1) : ℤ) : ℚ))
  let L : Polynomial ℚ :=
    ∑ i : Fin n, C (w i) * ∏ j ∈ Finset.univ.erase i, (X - C (a j : ℚ))
  let A : Polynomial ℚ := ∏ i : Fin n, (X - C (a i : ℚ))
  obtain ⟨hL_deg, hL_anch, hL_eval⟩ := h1 n (by omega) a ha_inj
  change L.natDegree < n at hL_deg
  change ∀ i : Fin n,
    L.eval (a i : ℚ) * (∏ j ∈ Finset.univ.erase i, ((a i + a j + 1 : ℤ) : ℚ)) =
      ((a i * (a i + 1) : ℤ) : ℚ) ^ n at hL_anch
  change ∀ (c x : ℚ), (∀ i : Fin n, x ≠ (a i : ℚ)) →
    ((X - C c) * A + L).eval x =
      (∏ i : Fin n, (x - (a i : ℚ))) * (x - c + ∑ i : Fin n, w i / (x - (a i : ℚ))) at hL_eval
  obtain ⟨hlevel, huniq⟩ := h2 n (by omega) a w r hr_inj hdisj
  obtain ⟨c, hc⟩ := hlevel hunit
  let P : Polynomial ℚ := (X - C c) * A + L
  have hA_monic : A.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hA_deg : A.natDegree = n := by
    dsimp [A]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hXA_monic : ((X - C c) * A).Monic :=
    (Polynomial.monic_X_sub_C c).mul hA_monic
  have hXA_deg : ((X - C c) * A).natDegree = n + 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C c).ne_zero hA_monic.ne_zero,
      Polynomial.natDegree_X_sub_C, hA_deg]
    omega
  have hP_deg : P.natDegree = n + 1 := by
    dsimp [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by omega : L.natDegree < ((X - C c) * A).natDegree)]
    exact hXA_deg
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    dsimp [P]
    rw [Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < n + 1),
      add_zero, ← hXA_deg, ← Polynomial.leadingCoeff, hXA_monic.leadingCoeff]
  have hP_eval : ∀ k : Fin (n + 1), P.eval (r k : ℚ) = 0 := by
    intro k
    have hne : ∀ i : Fin n, (r k : ℚ) ≠ (a i : ℚ) := fun i h => hdisj k i (Int.cast_injective h)
    dsimp only [P]
    rw [hL_eval c (r k : ℚ) hne]
    have h0 : (r k : ℚ) - c + ∑ i : Fin n, w i / ((r k : ℚ) - (a i : ℚ)) = 0 := by
      linarith [hc k]
    rw [h0, mul_zero]
  have hP_eq : P = ∏ k : Fin (n + 1), (X - C (r k : ℚ)) := huniq P hP_monic hP_deg hP_eval
  let H : Polynomial ℤ := ∏ k : Fin (n + 1), (X - C (r k))
  have hH_map : H.map (Int.castRingHom ℚ) = P := by
    rw [hP_eq]
    dsimp [H]
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom]
  refine ⟨a, H, ha_ne, ha_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [H]
    exact Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
  · dsimp [H]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  · dsimp [H]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
      exact (hr_ne k).1
  · dsimp [H]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have := (hr_ne k).2
      omega
  · intro i
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hHev : ((H.eval (a i) : ℤ) : ℚ) = P.eval (a i : ℚ) := by
      rw [← hH_map, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
      simp only [Int.cast_id, eq_intCast]
    have hA0 : A.eval (a i : ℚ) = 0 := by
      dsimp [A]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hPev : P.eval (a i : ℚ) = L.eval (a i : ℚ) := by
      dsimp only [P]
      rw [Polynomial.eval_add, Polynomial.eval_mul, hA0, mul_zero, zero_add]
    rw [hHev, hPev]
    have hanch := hL_anch i
    push_cast at hanch ⊢
    exact hanch
  · dsimp [H]
    rw [Polynomial.map_prod]
    refine Polynomial.Splits.prod fun k _ => ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Polynomial.Splits.X_sub_C _

theorem necessary : H1 → OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 → H3 := by
  classical
  intro h1 htarget n hn
  obtain ⟨G, hGdeg, hG0, hGsplit⟩ := htarget n hn
  let P : Polynomial ℤ := X ^ n * (X + 1) ^ (n + 1) + G.comp (X * (X + 1))
  obtain ⟨hPmonic, hPdeg⟩ := quad_shift_monic_and_deg n G hGdeg
  obtain ⟨y, hy_eq⟩ := monic_splits_over_int (2 * n + 1) P hPmonic hPdeg hGsplit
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
  have hy_ne : ∀ i : Fin (2 * n + 1), y i ≠ 0 ∧ y i ≠ -1 := by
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
  have hPanti : P - P.comp (-1 - X) = (2 * X + 1) * X ^ n * (X + 1) ^ n := by
    dsimp [P]
    rw [Polynomial.add_comp, Polynomial.comp_assoc, X_mul_X_add_one_comp_shift,
      base_poly_comp_shift]
    ring
  have hanch : ∀ i : Fin (2 * n + 1),
      (∏ j ∈ Finset.univ.erase i, (y i + y j + 1)) = (y i * (y i + 1)) ^ n := by
    intro i
    have hev := congrArg (fun p : Polynomial ℤ => p.eval (y i)) hPanti
    rw [Polynomial.eval_sub, Polynomial.eval_comp, hy_eq, Polynomial.eval_prod,
      Polynomial.eval_prod] at hev
    have hv0 : (∏ j : Fin (2 * n + 1), (X - C (y j)).eval (y i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hv0, zero_sub] at hev
    have hcomp_eval : (∏ j : Fin (2 * n + 1), (X - C (y j)).eval ((-1 - X : Polynomial ℤ).eval (y i))) =
        -(∏ j : Fin (2 * n + 1), (y i + y j + 1)) := by
      have hterm : ∀ j : Fin (2 * n + 1),
          (X - C (y j)).eval ((-1 - X : Polynomial ℤ).eval (y i)) = -(y i + y j + 1) := by
        intro j
        simp only [Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_one,
          Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_neg,
        Finset.card_univ, Fintype.card_fin]
      have hodd : (-1 : ℤ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd, neg_one_mul]
    rw [hcomp_eval, neg_neg, ← Finset.mul_prod_erase Finset.univ (fun j => y i + y j + 1) (Finset.mem_univ i)] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_pow] at hev
    have h2ne : 2 * y i + 1 ≠ 0 := by omega
    apply mul_left_cancel₀ h2ne
    rw [mul_pow]
    linarith [hev]
  have hy_quad_inj : Function.Injective (fun i : Fin (2 * n + 1) => y i * (y i + 1)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hfact : (y i - y j) * (y i + y j + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with hsub | hadd
    · have hyij : y i = y j := by linarith
      have hdvd : 2 * y i + 1 ∣ (y i * (y i + 1)) ^ n := by
        rw [← hanch i]
        have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
        have h2 : y i + y j + 1 = 2 * y i + 1 := by omega
        rw [← h2]
        exact Finset.dvd_prod_of_mem _ hmem
      have hcop1 : IsCoprime (2 * y i + 1) (y i) := ⟨1, -2, by ring⟩
      have hcop2 : IsCoprime (2 * y i + 1) (y i + 1) := ⟨-1, 2, by ring⟩
      have hcop : IsCoprime (2 * y i + 1) ((y i * (y i + 1)) ^ n) :=
        (hcop1.mul_right hcop2).pow_right
      obtain ⟨u, v, huv⟩ := hcop
      obtain ⟨k, hk⟩ := hdvd
      have hmul1 : (2 * y i + 1) * (u + v * k) = 1 := by rw [hk] at huv; linarith
      have hne01 := hy_ne i
      have hge3 : 2 * y i + 1 ≥ 3 ∨ 2 * y i + 1 ≤ -3 := by omega
      have hb3 : u + v * k ≥ 1 ∨ u + v * k = 0 ∨ u + v * k ≤ -1 := by omega
      rcases hb3 with hb | hb | hb <;> rcases hge3 with ha | ha <;> nlinarith
    · have hprod0 : (y i * (y i + 1)) ^ n = 0 := by
        rw [← hanch i]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩) hadd
      have hbase0 : y i * (y i + 1) = 0 := by
        by_contra hne0
        exact pow_ne_zero n hne0 hprod0
      have hne01 := hy_ne i
      rcases mul_eq_zero.mp hbase0 with h0 | hm1 <;> omega
  let a : Fin n → ℤ := fun i => y ⟨i.1, by omega⟩
  let r : Fin (n + 1) → ℤ := fun k => -1 - y ⟨n + k.1, by omega⟩
  have ha_ne : ∀ i : Fin n, a i ≠ 0 ∧ a i ≠ -1 := fun i => hy_ne ⟨i.1, by omega⟩
  have ha_inj : Function.Injective (fun i : Fin n => a i * (a i + 1)) := by
    intro i j hij
    have hfin := hy_quad_inj hij
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hr_ne : ∀ k : Fin (n + 1), r k ≠ 0 ∧ r k ≠ -1 := by
    intro k
    have h := hy_ne ⟨n + k.1, by omega⟩
    dsimp [r]
    omega
  have hr_inj : Function.Injective r := by
    intro k l hkl
    dsimp [r] at hkl
    have hykl : y ⟨n + k.1, by omega⟩ = y ⟨n + l.1, by omega⟩ := by omega
    have hq : y ⟨n + k.1, by omega⟩ * (y ⟨n + k.1, by omega⟩ + 1) =
        y ⟨n + l.1, by omega⟩ * (y ⟨n + l.1, by omega⟩ + 1) := by rw [hykl]
    have hfin := hy_quad_inj hq
    have hval := congrArg Fin.val hfin
    exact Fin.ext (by dsimp at hval; omega)
  have hdisj : ∀ (k : Fin (n + 1)) (i : Fin n), r k ≠ a i := by
    intro k i heq
    have hq : y ⟨n + k.1, by omega⟩ * (y ⟨n + k.1, by omega⟩ + 1) =
        y ⟨i.1, by omega⟩ * (y ⟨i.1, by omega⟩ + 1) := by
      have hrq : r k * (r k + 1) = y ⟨n + k.1, by omega⟩ * (y ⟨n + k.1, by omega⟩ + 1) := by
        dsimp [r]; ring
      rw [← hrq, heq]
    have hfin := hy_quad_inj hq
    have hval := congrArg Fin.val hfin
    dsimp at hval
    omega
  let H : Polynomial ℤ := ∏ k : Fin (n + 1), (X - C (r k))
  have hH_eq : ∀ i : Fin n,
      H.eval (a i) * ∏ j ∈ Finset.univ.erase i, (a i + a j + 1) = (a i * (a i + 1)) ^ n := by
    intro i
    have hfull := hanch ⟨i.1, by omega⟩
    have hsplit := prod_fin_split n (fun j : Fin (2 * n + 1) => y ⟨i.1, by omega⟩ + y j + 1)
    have hleft : (∏ j : Fin n, (y ⟨i.1, by omega⟩ + y ⟨j.1, by omega⟩ + 1)) =
        (2 * a i + 1) * ∏ j ∈ Finset.univ.erase i, (a i + a j + 1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n => a i + a j + 1) (Finset.mem_univ i)]
      dsimp [a]
      congr 1
      ring
    have hfull' : (∏ j : Fin (2 * n + 1), (y ⟨i.1, by omega⟩ + y j + 1)) =
        (2 * a i + 1) * (a i * (a i + 1)) ^ n := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin (2 * n + 1) => y ⟨i.1, by omega⟩ + y j + 1) (Finset.mem_univ ⟨i.1, by omega⟩),
        hfull]
      dsimp [a]
      congr 1
      ring
    have hright : (∏ k : Fin (n + 1), (y ⟨i.1, by omega⟩ + y ⟨n + k.1, by omega⟩ + 1)) =
        H.eval (a i) := by
      dsimp [H, a, r]
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    have h2ne : 2 * a i + 1 ≠ 0 := by omega
    apply mul_left_cancel₀ h2ne
    rw [hfull', hleft, hright] at hsplit
    linarith [hsplit]
  let w : Fin n → ℚ := fun i =>
    ((a i * (a i + 1) : ℤ) : ℚ) ^ n /
      ∏ j ∈ Finset.univ.erase i,
        (((a i * (a i + 1) : ℤ) : ℚ) - ((a j * (a j + 1) : ℤ) : ℚ))
  let L : Polynomial ℚ :=
    ∑ i : Fin n, C (w i) * ∏ j ∈ Finset.univ.erase i, (X - C (a j : ℚ))
  let HQ : Polynomial ℚ := ∏ k : Fin (n + 1), (X - C (r k : ℚ))
  let A : Polynomial ℚ := ∏ i : Fin n, (X - C (a i : ℚ))
  obtain ⟨hL_deg, hL_anch, hL_eval⟩ := h1 n (by omega) a ha_inj
  change L.natDegree < n at hL_deg
  change ∀ i : Fin n,
    L.eval (a i : ℚ) * (∏ j ∈ Finset.univ.erase i, ((a i + a j + 1 : ℤ) : ℚ)) =
      ((a i * (a i + 1) : ℤ) : ℚ) ^ n at hL_anch
  change ∀ (c x : ℚ), (∀ i : Fin n, x ≠ (a i : ℚ)) →
    ((X - C c) * A + L).eval x =
      (∏ i : Fin n, (x - (a i : ℚ))) * (x - c + ∑ i : Fin n, w i / (x - (a i : ℚ))) at hL_eval
  have hHQ_monic : HQ.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
  have hHQ_deg : HQ.natDegree = n + 1 := by
    dsimp [HQ]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hA_monic : A.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hA_deg : A.natDegree = n := by
    dsimp [A]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hXA_monic : (X * A).Monic := Polynomial.monic_X.mul hA_monic
  have hXA_deg : (X * A).natDegree = n + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.monic_X.ne_zero hA_monic.ne_zero,
      Polynomial.natDegree_X, hA_deg]
    omega
  let D : Polynomial ℚ := HQ - X * A
  have hD_deg : D.natDegree ≤ n := by
    have hle : D.natDegree ≤ n + 1 := by
      dsimp [D]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (le_of_eq hHQ_deg) (le_of_eq hXA_deg))
    have hc0 : D.coeff (n + 1) = 0 := by
      dsimp [D]
      rw [Polynomial.coeff_sub]
      have h1' : HQ.coeff (n + 1) = 1 := by rw [← hHQ_deg]; exact hHQ_monic.leadingCoeff
      have h2' : (X * A).coeff (n + 1) = 1 := by rw [← hXA_deg]; exact hXA_monic.leadingCoeff
      linarith
    by_cases hD0 : D = 0
    · rw [hD0, Polynomial.natDegree_zero]; omega
    · have hne : D.natDegree ≠ n + 1 := by
        intro heq
        have hlc : D.coeff (n + 1) ≠ 0 := by
          rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hD0
        exact hlc hc0
      omega
  let c : ℚ := -(D.coeff n)
  let R : Polynomial ℚ := HQ - (X - C c) * A
  have hR_eq_D : R = D + C c * A := by
    dsimp [R, D]
    ring
  have hR_deg : R.natDegree < n := by
    have hle : R.natDegree ≤ n := by
      rw [hR_eq_D]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le hD_deg ?_)
      exact (Polynomial.natDegree_C_mul_le c A).trans (le_of_eq hA_deg)
    have hc0 : R.coeff n = 0 := by
      rw [hR_eq_D, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have hAn : A.coeff n = 1 := by rw [← hA_deg]; exact hA_monic.leadingCoeff
      rw [hAn]
      dsimp [c]
      ring
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.natDegree_zero]; omega
    · have hne : R.natDegree ≠ n := by
        intro heq
        have hlc : R.coeff n ≠ 0 := by
          rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hR0
        exact hlc hc0
      omega
  have hR_eq_L : R = L := by
    have hdiff_deg : (R - L).natDegree < n := by
      have hle : (R - L).natDegree ≤ max R.natDegree L.natDegree :=
        Polynomial.natDegree_sub_le _ _
      omega
    have ha_val_inj : Function.Injective (fun i : Fin n => (a i : ℚ)) := by
      intro i j hij
      have h1' : a i = a j := Int.cast_injective hij
      exact ha_inj (by dsimp; rw [h1'])
    let s : Finset ℚ := Finset.univ.image (fun i : Fin n => (a i : ℚ))
    have hs_card : s.card = n := by
      dsimp [s]
      rw [Finset.card_image_of_injective _ ha_val_inj, Finset.card_univ, Fintype.card_fin]
    have hdiff_eval : ∀ x ∈ s, (R - L).eval x = 0 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Polynomial.eval_sub]
      have hA0 : A.eval (a i : ℚ) = 0 := by
        dsimp [A]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hR_ai : R.eval (a i : ℚ) = HQ.eval (a i : ℚ) := by
        dsimp only [R]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, hA0, mul_zero, sub_zero]
      have hHQ_ai : HQ.eval (a i : ℚ) = ((H.eval (a i) : ℤ) : ℚ) := by
        dsimp [HQ, H]
        rw [Polynomial.eval_prod, Polynomial.eval_prod]
        push_cast
        refine Finset.prod_congr rfl fun k _ => ?_
        simp
      have hH_ai_eq : ((H.eval (a i) : ℤ) : ℚ) *
          (∏ j ∈ Finset.univ.erase i, ((a i + a j + 1 : ℤ) : ℚ)) =
          ((a i * (a i + 1) : ℤ) : ℚ) ^ n := by
        have h := congrArg (Int.cast : ℤ → ℚ) (hH_eq i)
        simpa using h
      have hprod_ne : (∏ j ∈ Finset.univ.erase i, ((a i + a j + 1 : ℤ) : ℚ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hqne : a i * (a i + 1) ≠ a j * (a j + 1) := fun h => hji (ha_inj h).symm
        have hsum_ne : a i + a j + 1 ≠ 0 := by
          intro h0
          have hj_eq : a j = -1 - a i := by omega
          apply hqne
          rw [hj_eq]
          ring
        exact_mod_cast hsum_ne
      have heq_ai : R.eval (a i : ℚ) = L.eval (a i : ℚ) := by
        apply mul_right_cancel₀ hprod_ne
        rw [hR_ai, hHQ_ai, hH_ai_eq, ← hL_anch i]
      linarith
    have hdiff0 : R - L = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (R - L) s hdiff_eval
        (by omega)
    exact sub_eq_zero.mp hdiff0
  have hHQ_form : HQ = (X - C c) * A + L := by
    rw [← hR_eq_L]
    dsimp [R]
    ring
  have hphi : ∀ k : Fin (n + 1),
      (r k : ℚ) + ∑ i : Fin n, w i / ((r k : ℚ) - (a i : ℚ)) = c := by
    intro k
    have hne : ∀ i : Fin n, (r k : ℚ) ≠ (a i : ℚ) := fun i h => hdisj k i (Int.cast_injective h)
    have hHQ0 : HQ.eval (r k : ℚ) = 0 := by
      dsimp [HQ]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    rw [hHQ_form, hL_eval c (r k : ℚ) hne] at hHQ0
    have hA_ne : (∏ i : Fin n, ((r k : ℚ) - (a i : ℚ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hne i)
    have h0 := (mul_eq_zero.mp hHQ0).resolve_left hA_ne
    linarith
  refine ⟨a, r, ha_ne, ha_inj, hr_ne, hr_inj, hdisj, ?_⟩
  intro k l hkl
  have hdiff_ne : (r k : ℚ) - (r l : ℚ) ≠ 0 := by
    intro h0
    apply hkl
    apply hr_inj
    exact Int.cast_injective (sub_eq_zero.mp h0)
  have hsub : ((r k : ℚ) - (r l : ℚ)) +
      ∑ i : Fin n,
        (w i / ((r k : ℚ) - (a i : ℚ)) -
          w i / ((r l : ℚ) - (a i : ℚ))) = 0 := by
    rw [Finset.sum_sub_distrib]
    linarith [hphi k, hphi l]
  have hterm : ∀ i : Fin n,
      w i / ((r k : ℚ) - (a i : ℚ)) -
        w i / ((r l : ℚ) - (a i : ℚ)) =
      -((r k : ℚ) - (r l : ℚ)) *
        (w i / (((r k : ℚ) - (a i : ℚ)) * ((r l : ℚ) - (a i : ℚ)))) := by
    intro i
    have h1' : (r k : ℚ) - (a i : ℚ) ≠ 0 :=
      sub_ne_zero.mpr fun h => hdisj k i (Int.cast_injective h)
    have h2' : (r l : ℚ) - (a i : ℚ) ≠ 0 :=
      sub_ne_zero.mpr fun h => hdisj l i (Int.cast_injective h)
    field_simp [h1', h2']
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum] at hsub
  have hfac : ((r k : ℚ) - (r l : ℚ)) *
      (1 - ∑ i : Fin n,
        w i / (((r k : ℚ) - (a i : ℚ)) * ((r l : ℚ) - (a i : ℚ)))) = 0 := by
    linarith
  have hzero := (mul_eq_zero.mp hfac).resolve_left hdiff_ne
  change ∑ i : Fin n, w i / (((r k : ℚ) - (a i : ℚ)) * ((r l : ℚ) - (a i : ℚ))) = 1
  linarith

end OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
