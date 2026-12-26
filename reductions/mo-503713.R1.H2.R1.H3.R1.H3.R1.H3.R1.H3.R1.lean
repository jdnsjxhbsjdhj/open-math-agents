import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Half-degree anchor-interpolation splitting reduction for MathOverflow 503713.

This reduction halves the polynomial splitting degree in
OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 from 2n + 1 down to n + 1.
Instead of searching for a degree-(2n + 1) polynomial
  X^n * (X + 1)^(n + 1) + G(X * (X + 1))
splitting over Q, it suffices to choose n integer anchors a_0, ..., a_{n-1} not in {0, -1}
with pairwise distinct quadratic values a_i * (a_i + 1) and a monic degree-(n + 1) integer
polynomial H splitting over Q with H(0) != 0 and H(-1) != 0 that satisfies the n anchor
product equations
  H(a_i) * prod_{j != i} (a_i + a_j + 1) = (a_i * (a_i + 1))^n.

The reduction splits OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 into three hypotheses:
  H1: Shift-antisymmetric degree-drop vanishing: an integer polynomial D of degree at most 2n
      with D(-1 - X) = -D(X) vanishing at n integers a_i with distinct a_i * (a_i + 1) is 0.
  H2: Half-degree anchor-interpolation lifting: the product
      f = (prod_i (X - a_i)) * ((-1)^(n + 1) * H(-1 - X)) is monic of degree 2n + 1, splits
      over Q, has f(0) != 0, and makes D = f - f(-1 - X) - (2X + 1) X^n (X + 1)^n have degree
      at most 2n and vanish at each anchor a_i.
  H3: Existence (for every n > 2) of n anchors a_i and a monic degree-(n + 1) integer
      polynomial H splitting over Q solving the n anchor-product equations.

The companion theorem necessary proves OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 -> H3,
certifying that this reduction is lossless.
-/

namespace PretzelAnchor
open Polynomial Finset PretzelQuadShift

theorem neg_one_sub_X_invol_int : ((-1 - X : Polynomial ℤ).comp (-1 - X)) = X := by
  simp only [Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.one_comp, Polynomial.X_comp]
  ring

theorem shift_rhs_antisym (n : ℕ) :
    (((2 * X + 1) * X ^ n * (X + 1) ^ n : Polynomial ℤ).comp (-1 - X)) =
      -((2 * X + 1) * X ^ n * (X + 1) ^ n) := by
  simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.ofNat_comp,
    Polynomial.X_comp, Polynomial.one_comp]
  have h1 : (-1 - X : Polynomial ℤ) ^ n = (-1 : Polynomial ℤ) ^ n * (X + 1) ^ n := by
    rw [show (-1 - X : Polynomial ℤ) = (-1) * (X + 1) by ring, mul_pow]
  have h2 : (-1 - X + 1 : Polynomial ℤ) ^ n = (-1 : Polynomial ℤ) ^ n * X ^ n := by
    rw [show (-1 - X + 1 : Polynomial ℤ) = (-1) * X by ring, mul_pow]
  rw [h1, h2]
  have heven : (-1 : Polynomial ℤ) ^ n * (-1 : Polynomial ℤ) ^ n = 1 := by
    rw [← pow_add, show n + n = 2 * n by omega, pow_mul]
    norm_num
  calc
    (2 * (-1 - X : Polynomial ℤ) + 1) * ((-1 : Polynomial ℤ) ^ n * (X + 1) ^ n) *
        ((-1 : Polynomial ℤ) ^ n * X ^ n)
        = (2 * (-1 - X : Polynomial ℤ) + 1) * ((-1 : Polynomial ℤ) ^ n * (-1 : Polynomial ℤ) ^ n) *
            (X ^ n * (X + 1) ^ n) := by ring
    _ = (2 * (-1 - X : Polynomial ℤ) + 1) * 1 * (X ^ n * (X + 1) ^ n) := by rw [heven]
    _ = -((2 * X + 1) * X ^ n * (X + 1) ^ n) := by ring

theorem monic_splits_over_int (m : ℕ) (P : Polynomial ℤ)
    (hPmonic : P.Monic) (hPdeg : P.natDegree = m)
    (hPsplit : (P.map (Int.castRingHom ℚ)).Splits) :
    ∃ y : Fin m → ℤ, P = ∏ i : Fin m, (X - C (y i)) := by
  let PQ : Polynomial ℚ := P.map (Int.castRingHom ℚ)
  have hPQmonic : PQ.Monic := hPmonic.map (Int.castRingHom ℚ)
  have hPQdeg : PQ.natDegree = m := by
    dsimp [PQ]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hPdeg]
  have hcard : PQ.roots.card = m := by
    rw [← hPsplit.natDegree_eq_card_roots, hPQdeg]
  have hprod : PQ = (PQ.roots.map fun r => X - C r).prod :=
    hPsplit.eq_prod_roots_of_monic hPQmonic
  have hint : ∀ r ∈ PQ.roots, ((r.num : ℤ) : ℚ) = r := by
    intro r hr
    have hroot : PQ.IsRoot r := (Polynomial.mem_roots hPQmonic.ne_zero).mp hr
    have haeval : Polynomial.aeval r P = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact hroot
    obtain ⟨r', hr', _⟩ := exists_integer_of_is_root_of_monic hPmonic haeval
    have hcast : r = (r' : ℚ) := hr'
    rw [hcast]
    simp
  let l : List ℚ := PQ.roots.toList
  have hl_len : l.length = m := by
    dsimp [l]
    rw [Multiset.length_toList, hcard]
  let y : Fin m → ℤ := fun i => (l.get ⟨i.1, by omega⟩).num
  refine ⟨y, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  change PQ = (∏ i : Fin m, (X - C (y i))).map (Int.castRingHom ℚ)
  rw [Polynomial.map_prod]
  have hmap_term : ∀ i : Fin m,
      (X - C (y i)).map (Int.castRingHom ℚ) = X - C (l.get ⟨i.1, by omega⟩) := by
    intro i
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp only [Int.coe_castRingHom]
    congr 1
    dsimp [y]
    have hmem : l.get ⟨i.1, by omega⟩ ∈ PQ.roots := by
      have hm : l.get ⟨i.1, by omega⟩ ∈ l := List.get_mem l ⟨i.1, by omega⟩
      exact Multiset.mem_toList.mp hm
    exact congrArg C (hint _ hmem)
  rw [Finset.prod_congr rfl fun i _ => hmap_term i]
  have hlist_prod : (∏ i : Fin m, (X - C (l.get ⟨i.1, by omega⟩))) =
      (l.map fun r => X - C r).prod := by
    have h1 : (l.map fun r => X - C r) =
        List.ofFn (fun i : Fin m => X - C (l.get ⟨i.1, by omega⟩)) := by
      apply List.ext_getElem
      · simp [hl_len]
      · intro k hk1 hk2
        simp
    rw [h1, List.prod_ofFn]
  rw [hlist_prod, hprod]
  dsimp [l]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]

theorem prod_fin_split (n : ℕ) (g : Fin (2 * n + 1) → ℤ) :
    (∏ j : Fin (2 * n + 1), g j) =
      (∏ j : Fin n, g ⟨j.1, by omega⟩) * (∏ k : Fin (n + 1), g ⟨n + k.1, by omega⟩) := by
  have heq : (∏ j : Fin (2 * n + 1), g j) =
      ∏ j : Fin (n + (n + 1)), g ⟨j.1, by omega⟩ := by
    refine Fintype.prod_equiv (finCongr (by omega : 2 * n + 1 = n + (n + 1))) _ _ ?_
    intro x
    rfl
  rw [heq, Fin.prod_univ_add]
  congr 1

end PretzelAnchor

namespace OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
open Polynomial Finset PretzelQuadShift PretzelAnchor

/-- Shift-antisymmetric degree-drop vanishing: any integer polynomial D of degree at most 2*n
satisfying D(-1 - X) = -D(X) that vanishes at n integers a_i with pairwise distinct
quadratic values a_i * (a_i + 1) must be identically zero. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Polynomial ℤ), D.natDegree ≤ 2 * n →
    D.comp (-1 - X) = -D →
    ∀ (a : Fin n → ℤ), Function.Injective (fun i => a i * (a i + 1)) →
      (∀ i : Fin n, D.eval (a i) = 0) →
      D = 0

/-- Half-degree anchor-interpolation lifting: given n anchors a_i != 0 and a monic degree-(n+1)
integer polynomial H with H(-1) != 0 splitting over Q that satisfies the n anchor-product equations
H(a_i) * prod_{j != i} (a_i + a_j + 1) = (a_i * (a_i + 1))^n, there exists a monic degree-(2n+1)
integer polynomial f splitting over Q with f(0) != 0 such that
D = f - f(-1 - X) - (2X + 1) X^n (X + 1)^n has degree at most 2n and vanishes at every a_i. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ) (H : Polynomial ℤ),
    (∀ i : Fin n, a i ≠ 0) →
    H.Monic → H.natDegree = n + 1 →
    H.eval (-1) ≠ 0 →
    (H.map (Int.castRingHom ℚ)).Splits →
    (∀ i : Fin n,
      H.eval (a i) * ∏ j ∈ Finset.univ.erase i, (a i + a j + 1) = (a i * (a i + 1)) ^ n) →
    ∃ f : Polynomial ℤ,
      f.Monic ∧ f.natDegree = 2 * n + 1 ∧
      f.eval 0 ≠ 0 ∧
      (f.map (Int.castRingHom ℚ)).Splits ∧
      (f - f.comp (-1 - X) - (2 * X + 1) * X ^ n * (X + 1) ^ n).natDegree ≤ 2 * n ∧
      ∀ i : Fin n, (f - f.comp (-1 - X) - (2 * X + 1) * X ^ n * (X + 1) ^ n).eval (a i) = 0

/-- Half-degree anchor-interpolation splitting: for every n > 2 there exist n integer anchors
a_i not in {0, -1} with pairwise distinct quadratic values a_i * (a_i + 1) and a monic integer
polynomial H of degree n + 1 with H(0) != 0 and H(-1) != 0 splitting over Q such that
H(a_i) * prod_{j != i} (a_i + a_j + 1) = (a_i * (a_i + 1))^n for all i. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ (a : Fin n → ℤ) (H : Polynomial ℤ),
      (∀ i : Fin n, a i ≠ 0 ∧ a i ≠ -1) ∧
      Function.Injective (fun i => a i * (a i + 1)) ∧
      H.Monic ∧ H.natDegree = n + 1 ∧
      H.eval 0 ≠ 0 ∧ H.eval (-1) ≠ 0 ∧
      (∀ i : Fin n,
        H.eval (a i) * ∏ j ∈ Finset.univ.erase i, (a i + a j + 1) = (a i * (a i + 1)) ^ n) ∧
      (H.map (Int.castRingHom ℚ)).Splits

theorem main : H1 → H2 → H3 → OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 n hn
  obtain ⟨a, H, ha_ne, ha_inj, hH_monic, hH_deg, _, hHm1, hH_eq, hH_splits⟩ := h3 n hn
  obtain ⟨f, hf_monic, hf_deg, hf0, hf_splits, hD_deg, hD_eval⟩ :=
    h2 n a H (fun i => (ha_ne i).1) hH_monic hH_deg hHm1 hH_splits hH_eq
  let D : Polynomial ℤ := f - f.comp (-1 - X) - (2 * X + 1) * X ^ n * (X + 1) ^ n
  have hD_anti : D.comp (-1 - X) = -D := by
    dsimp [D]
    rw [Polynomial.sub_comp, Polynomial.sub_comp, Polynomial.comp_assoc,
      neg_one_sub_X_invol_int, Polynomial.comp_X, shift_rhs_antisym n]
    ring
  have hD_zero : D = 0 := h1 n D hD_deg hD_anti a ha_inj hD_eval
  have hf_anti : f - f.comp (-1 - X) = (2 * X + 1) * X ^ n * (X + 1) ^ n := by
    dsimp [D] at hD_zero
    exact sub_eq_zero.mp hD_zero
  let h : Polynomial ℤ := f - X ^ n * (X + 1) ^ (n + 1)
  have hh_sym : h.comp (-1 - X) = h := by
    dsimp [h]
    rw [Polynomial.sub_comp, base_poly_comp_shift]
    linear_combination -hf_anti
  have hh_deg : h.natDegree ≤ 2 * n := by
    have hle : h.natDegree ≤ 2 * n + 1 := by
      dsimp [h]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (le_of_eq hf_deg) (le_of_eq (base_poly_natDegree n)))
    have hc0 : h.coeff (2 * n + 1) = 0 := by
      dsimp [h]
      rw [Polynomial.coeff_sub]
      have h1' : f.coeff (2 * n + 1) = 1 := by rw [← hf_deg]; exact hf_monic.leadingCoeff
      have h2' : (X ^ n * (X + 1) ^ (n + 1) : Polynomial ℤ).coeff (2 * n + 1) = 1 := by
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
  have hPeq : X ^ n * (X + 1) ^ (n + 1) + G.comp (X * (X + 1)) = f := by
    rw [hGeq]; dsimp [h]; ring
  have hG0 : G.eval 0 ≠ 0 := by
    have hev := congrArg (fun p : Polynomial ℤ => p.eval 0) hPeq
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp, zero_pow (by omega : n ≠ 0), zero_mul,
      zero_add] at hev
    rw [hev]
    exact hf0
  refine ⟨G, hGdeg', hG0, ?_⟩
  rw [hPeq]
  exact hf_splits

theorem necessary : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 → H3 := by
  intro htarget n hn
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
  let H : Polynomial ℤ := ∏ k : Fin (n + 1), (X - C (-1 - y ⟨n + k.1, by omega⟩))
  refine ⟨a, H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hy_ne ⟨i.1, by omega⟩
  · intro i j hij
    have hfin := hy_quad_inj hij
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · dsimp [H]
    exact Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
  · dsimp [H]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  · dsimp [H]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have := (hy_ne ⟨n + k.1, by omega⟩).2
      omega
  · dsimp [H]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have := (hy_ne ⟨n + k.1, by omega⟩).1
      omega
  · intro i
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
      dsimp [H, a]
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    have h2ne : 2 * a i + 1 ≠ 0 := by omega
    apply mul_left_cancel₀ h2ne
    rw [hfull', hleft, hright] at hsplit
    linarith [hsplit]
  · dsimp [H]
    rw [Polynomial.map_prod]
    refine Polynomial.Splits.prod fun k _ => ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Polynomial.Splits.X_sub_C _

end OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
