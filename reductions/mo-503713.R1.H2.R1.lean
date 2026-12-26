import OMAReductions.R_mo_503713_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Triangular-number Euler-Lagrange reduction for MathOverflow 503713.

For odd integers b_i = |2*y_i + 1| > 1, write the triangular number
t_i = y_i * (y_i + 1) / 2 = (b_i^2 - 1) / 8.
The polynomial square identity Q^2 - X*(X-1)^(2n) = prod_i (b_i^2 - X)
with deg Q <= n is equivalent to the vanishing of n rational Euler-Lagrange
divided-difference sums at the 2n+1 distinct triangular nodes t_i:
  sum_i (2*y_i + 1) * t_i^(n + d) / prod_{j != i} (t_i - t_j) = 0   (0 <= d < n).

This reduction splits OMA.R_mo_503713_R1.H2 into three hypotheses:
  H1: Lagrange degree-drop criterion over Q.
  H2: 8-adic Gauss lifting from rational triangular interpolation to an integer
      polynomial Q solving the square identity.
  H3: Existence of triangular nodes y_i (for every n > 2) satisfying the n
      Euler-Lagrange vanishing equations (eliminating parity and Q completely).

The companion theorem `necessary` proves H2 -> H3, so the reduction is lossless.
-/

namespace PretzelTriangular
open Polynomial Finset

theorem coeff_interpolate_top (n : ℕ) (t z : Fin (2 * n + 1) → ℚ)
    (ht : Function.Injective t) :
    (Lagrange.interpolate Finset.univ t z).coeff (2 * n) =
      ∑ i : Fin (2 * n + 1), z i / ∏ j ∈ Finset.univ.erase i, (t i - t j) := by
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, div_eq_mul_inv]
  congr 1
  have hdeg : (Lagrange.basis Finset.univ t i).natDegree = 2 * n := by
    rw [Lagrange.natDegree_basis (ht.injOn) (Finset.mem_univ i)]
    simp
  have hlc : (Lagrange.basis Finset.univ t i).coeff (2 * n) =
      (Lagrange.basis Finset.univ t i).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg]
  rw [hlc, Lagrange.basis, Polynomial.leadingCoeff_prod]
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : t i ≠ t j := fun h => (Finset.mem_erase.mp hj).1 (ht h).symm
  have hinv : (t i - t j)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hne)
  rw [Lagrange.basisDivisor, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_X_sub_C, mul_one]

theorem euler_vanishing (n : ℕ) (t : Fin (2 * n + 1) → ℚ)
    (ht : Function.Injective t) (f : Polynomial ℚ) (hf : f.natDegree < 2 * n) :
    ∑ i : Fin (2 * n + 1), f.eval (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j) = 0 := by
  have hdeg : f.degree < (Finset.univ : Finset (Fin (2 * n + 1))).card := by
    by_cases h0 : f = 0
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      simp only [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (by omega : f.natDegree < 2 * n + 1)
  have heq := Lagrange.eq_interpolate (s := Finset.univ) (v := t) (f := f) ht.injOn hdeg
  have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff (2 * n)) heq
  rw [coeff_interpolate_top n t (fun i => f.eval (t i)) ht] at hcoeff
  rw [← hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hf]

theorem two_mul_tri (y : ℤ) : 2 * (y * (y + 1) / 2) = y * (y + 1) := by
  have h : (2 : ℤ) ∣ y * (y + 1) := by
    rcases Int.even_or_odd y with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (2 * k + 1), ?_⟩; rw [hk]; ring
    · refine ⟨(2 * k + 1) * (k + 1), ?_⟩; rw [hk]; ring
  exact Int.mul_ediv_cancel' h

theorem eight_mul_tri_add_one (y : ℤ) :
    8 * (y * (y + 1) / 2) + 1 = (2 * y + 1) ^ 2 := by
  have h := two_mul_tri y
  linarith [sq (2 * y + 1)]

end PretzelTriangular

namespace OMA.R_mo_503713_R1_H2_R1
open Polynomial Finset PretzelTriangular

/-- Lagrange degree-drop criterion: vanishing of the n Euler-Lagrange divided-difference sums
forces the interpolant through 2n+1 distinct rational nodes to have degree at most n. -/
def H1 : Prop :=
  ∀ (n : ℕ) (t z : Fin (2 * n + 1) → ℚ), Function.Injective t →
    (∀ d : ℕ, d < n →
      ∑ i : Fin (2 * n + 1), z i * (t i) ^ d / ∏ j ∈ Finset.univ.erase i, (t i - t j) = 0) →
    ∃ R : Polynomial ℚ, R.natDegree ≤ n ∧ ∀ i, R.eval (t i) = z i

/-- 8-adic Gauss lifting: any rational polynomial of degree at most n interpolating
(2*y_i + 1) * t_i^n at 2n+1 distinct triangular nodes t_i = y_i*(y_i+1)/2 lifts to an
integer polynomial Q of degree at most n solving the pretzel square identity. -/
def H2 : Prop :=
  ∀ (n : ℕ) (y : Fin (2 * n + 1) → ℤ),
    (∀ i, y i ≠ 0 ∧ y i ≠ -1) →
    Function.Injective (fun i => y i * (y i + 1) / 2) →
    (∃ R : Polynomial ℚ, R.natDegree ≤ n ∧
      ∀ i, R.eval ((y i * (y i + 1) / 2 : ℤ) : ℚ) =
        (((2 * y i + 1) * (y i * (y i + 1) / 2) ^ n : ℤ) : ℚ)) →
    ∃ Q : Polynomial ℤ, Q.natDegree ≤ n ∧
      Q ^ 2 - X * (X - 1) ^ (2 * n) = ∏ i, (C ((2 * y i + 1) ^ 2) - X)

/-- Pure triangular Euler-Lagrange existence: for every n > 2 there exist 2n+1 integers
y_i not in {0, -1} with distinct triangular numbers t_i = y_i*(y_i+1)/2 satisfying the
n rational Euler-Lagrange vanishing equations. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ y : Fin (2 * n + 1) → ℤ,
      (∀ i, y i ≠ 0 ∧ y i ≠ -1) ∧
      Function.Injective (fun i => y i * (y i + 1) / 2) ∧
      ∀ d : ℕ, d < n →
        ∑ i : Fin (2 * n + 1),
          (((2 * y i + 1) * (y i * (y i + 1) / 2) ^ (n + d) : ℤ) : ℚ) /
            ∏ j ∈ Finset.univ.erase i,
              (((y i * (y i + 1) / 2 : ℤ) : ℚ) - ((y j * (y j + 1) / 2 : ℤ) : ℚ)) = 0

theorem main : H1 → H2 → H3 → OMA.R_mo_503713_R1.H2 := by
  intro h1 h2 h3 n hn
  obtain ⟨y, hy, ht_inj, hvan⟩ := h3 n hn
  let tZ : Fin (2 * n + 1) → ℤ := fun i => y i * (y i + 1) / 2
  let tQ : Fin (2 * n + 1) → ℚ := fun i => (tZ i : ℚ)
  have htQ_inj : Function.Injective tQ := fun i j hij => ht_inj (Int.cast_injective hij)
  have hvan' : ∀ d : ℕ, d < n →
      ∑ i : Fin (2 * n + 1),
        (((2 * y i + 1) * (tZ i) ^ n : ℤ) : ℚ) * (tQ i) ^ d /
          ∏ j ∈ Finset.univ.erase i, (tQ i - tQ j) = 0 := by
    intro d hd
    have h := hvan d hd
    convert h using 2 with i
    congr 1
    push_cast
    rw [pow_add, mul_assoc]
  obtain ⟨R, hRdeg, hReval⟩ := h1 n tQ (fun i => (((2 * y i + 1) * (tZ i) ^ n : ℤ) : ℚ)) htQ_inj hvan'
  obtain ⟨Q, hQdeg, hQsq⟩ := h2 n y hy ht_inj ⟨R, hRdeg, hReval⟩
  refine ⟨fun i => |2 * y i + 1|, ?_, ?_, Q, hQdeg, ?_⟩
  · intro i
    have ⟨h0, h1'⟩ := hy i
    dsimp only
    constructor
    · rcases le_or_gt 0 (2 * y i + 1) with hp | hn'
      · rw [abs_of_nonneg hp]; exact ⟨y i, rfl⟩
      · rw [abs_of_neg hn']; exact ⟨-y i - 1, by omega⟩
    · rw [lt_abs]; omega
  · intro i j hij
    dsimp only at hij
    have hsq : (2 * y i + 1) ^ 2 = (2 * y j + 1) ^ 2 := by
      rw [← sq_abs (2 * y i + 1), hij, sq_abs]
    have h8i := eight_mul_tri_add_one (y i)
    have h8j := eight_mul_tri_add_one (y j)
    apply ht_inj
    dsimp only
    omega
  · simpa only [sq_abs] using hQsq

theorem necessary : OMA.R_mo_503713_R1.H2 → H3 := by
  classical
  intro h n hn
  obtain ⟨b, hgood, hbinj, Q, hQdeg, hQsq⟩ := h n hn
  have hlevels : ∀ i, Q.eval ((b i) ^ 2) = b i * ((b i) ^ 2 - 1) ^ n ∨
      Q.eval ((b i) ^ 2) = -(b i * ((b i) ^ 2 - 1) ^ n) := by
    intro i
    have eq := congrArg (fun p : Polynomial ℤ => p.eval ((b i) ^ 2)) hQsq
    simp only [eval_sub, eval_pow, eval_mul, eval_X, eval_one, eval_prod, eval_C] at eq
    have hz : (∏ j : Fin (2 * n + 1), ((b j) ^ 2 - (b i) ^ 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hz] at eq
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [mul_pow, ← pow_mul, Nat.mul_comm n 2]
    linarith
  let x : Fin (2 * n + 1) → ℤ := fun i =>
    if Q.eval ((b i) ^ 2) = b i * ((b i) ^ 2 - 1) ^ n then b i else -b i
  have hx_sign : ∀ i, x i = b i ∨ x i = -b i := by
    intro i; dsimp [x]; split_ifs <;> simp
  have hx_eval : ∀ i, Q.eval ((b i) ^ 2) = x i * ((b i) ^ 2 - 1) ^ n := by
    intro i
    dsimp [x]
    split_ifs with hc
    · exact hc
    · rw [neg_mul]; exact (hlevels i).resolve_left hc
  have hx_odd : ∀ i, Odd (x i) := by
    intro i
    rcases hx_sign i with h1' | h1'
    · rw [h1']; exact (hgood i).1
    · rw [h1']; exact (hgood i).1.neg
  have hx_sq : ∀ i, (x i) ^ 2 = (b i) ^ 2 := by
    intro i
    rcases hx_sign i with h1' | h1' <;> simp [h1']
  let y : Fin (2 * n + 1) → ℤ := fun i => (x i - 1) / 2
  have hy_eq : ∀ i, 2 * y i + 1 = x i := by
    intro i
    obtain ⟨k, hk⟩ := hx_odd i
    dsimp [y]
    omega
  have hy_ne : ∀ i, y i ≠ 0 ∧ y i ≠ -1 := by
    intro i
    have hgt := (hgood i).2
    have h2 := hy_eq i
    rcases hx_sign i with h1' | h1' <;> omega
  have ht_eq : ∀ i, 8 * (y i * (y i + 1) / 2) = (b i) ^ 2 - 1 := by
    intro i
    have h8 := eight_mul_tri_add_one (y i)
    rw [hy_eq i, hx_sq i] at h8
    omega
  have ht_inj : Function.Injective (fun i => y i * (y i + 1) / 2) := by
    intro i j hij
    dsimp only at hij
    have hsq : (b i) ^ 2 = (b j) ^ 2 := by
      have hi := ht_eq i
      have hj := ht_eq j
      omega
    have hbi := (hgood i).2
    have hbj := (hgood j).2
    apply hbinj
    nlinarith
  refine ⟨y, hy_ne, ht_inj, ?_⟩
  let R : Polynomial ℚ := C ((8 : ℚ) ^ n)⁻¹ * (Q.map (Int.castRingHom ℚ)).comp (1 + 8 * X)
  have hRdeg : R.natDegree ≤ n := by
    dsimp [R]
    calc
      (C ((8 : ℚ) ^ n)⁻¹ * (Q.map (Int.castRingHom ℚ)).comp (1 + 8 * X)).natDegree
          ≤ (C ((8 : ℚ) ^ n)⁻¹).natDegree + ((Q.map (Int.castRingHom ℚ)).comp (1 + 8 * X)).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 0 + (Q.map (Int.castRingHom ℚ)).natDegree * (1 + 8 * X : Polynomial ℚ).natDegree := by
            rw [Polynomial.natDegree_C]
            exact Nat.add_le_add_left Polynomial.natDegree_comp_le 0
      _ ≤ 0 + Q.natDegree * 1 := by
            have h18 : (1 + 8 * X : Polynomial ℚ).natDegree ≤ 1 := by
              calc
                (1 + 8 * X : Polynomial ℚ).natDegree ≤ max (1 : Polynomial ℚ).natDegree (8 * X : Polynomial ℚ).natDegree :=
                  Polynomial.natDegree_add_le _ _
                _ ≤ 1 := by
                  simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
                  calc
                    (8 * X : Polynomial ℚ).natDegree ≤ (8 : Polynomial ℚ).natDegree + (X : Polynomial ℚ).natDegree :=
                      Polynomial.natDegree_mul_le
                    _ = 1 := by simp
            have hm : (Q.map (Int.castRingHom ℚ)).natDegree ≤ Q.natDegree :=
              Polynomial.natDegree_map_le
            exact Nat.add_le_add_left (Nat.mul_le_mul hm h18) 0
      _ ≤ n := by omega
  have hReval : ∀ i, R.eval ((y i * (y i + 1) / 2 : ℤ) : ℚ) =
      (((2 * y i + 1) * (y i * (y i + 1) / 2) ^ n : ℤ) : ℚ) := by
    intro i
    dsimp [R]
    rw [eval_mul, eval_C, eval_comp, eval_add, eval_one, eval_mul, eval_ofNat, eval_X]
    have h8i : (1 + 8 * ((y i * (y i + 1) / 2 : ℤ) : ℚ)) = (((b i) ^ 2 : ℤ) : ℚ) := by
      have := ht_eq i
      exact_mod_cast (by omega : 1 + 8 * (y i * (y i + 1) / 2) = (b i) ^ 2)
    rw [h8i, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    simp only [Int.cast_id, eq_intCast]
    have hev := hx_eval i
    rw [hev, ← hy_eq i]
    have hbm1 : (((b i) ^ 2 - 1 : ℤ) : ℚ) = 8 * ((y i * (y i + 1) / 2 : ℤ) : ℚ) := by
      have := ht_eq i
      exact_mod_cast (by omega : (b i) ^ 2 - 1 = 8 * (y i * (y i + 1) / 2))
    push_cast at hbm1 ⊢
    rw [hbm1, mul_pow]
    have h8ne : ((8 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [h8ne]
  intro d hd
  have hfd : (R * X ^ d).natDegree < 2 * n := by
    calc
      (R * X ^ d).natDegree ≤ R.natDegree + (X ^ d : Polynomial ℚ).natDegree :=
        Polynomial.natDegree_mul_le
      _ = R.natDegree + d := by rw [Polynomial.natDegree_X_pow]
      _ < 2 * n := by omega
  have htQ_inj : Function.Injective (fun i : Fin (2 * n + 1) => ((y i * (y i + 1) / 2 : ℤ) : ℚ)) :=
    fun i j hij => ht_inj (Int.cast_injective hij)
  have hv := euler_vanishing n (fun i => ((y i * (y i + 1) / 2 : ℤ) : ℚ)) htQ_inj (R * X ^ d) hfd
  convert hv using 2 with i
  congr 1
  rw [eval_mul, hReval i, eval_pow, eval_X]
  push_cast
  rw [pow_add, mul_assoc]

end OMA.R_mo_503713_R1_H2_R1
