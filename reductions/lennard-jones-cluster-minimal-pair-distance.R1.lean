import OMAStatements.S_lennard_jones_cluster_minimal_pair_distance
import Mathlib

/-!
Reduction of `lennard-jones-cluster-minimal-pair-distance` by proving the exact
pair-energy sign and minimum properties and solving the dimer case `N = 2`
directly, then splitting the remaining clusters into:
* `H1`: small clusters (`3 ≤ N ≤ 12`, below the first icosahedral shell);
* `H2`: larger clusters (`13 ≤ N`).
-/

namespace OMA.R_lennard_jones_cluster_minimal_pair_distance_R1

open OMA.S_lennard_jones_cluster_minimal_pair_distance

private lemma pairEnergy_nonneg_of_le_one {r : ℝ} (hr : 0 < r) (hle : r ≤ 1) :
    0 ≤ pairEnergy r := by
  unfold pairEnergy
  have hr6 : 0 < r ^ 6 := pow_pos hr 6
  have hr12 : 0 < r ^ 12 := pow_pos hr 12
  have hpow : r ^ 12 ≤ r ^ 6 := by
    have : r ^ 6 ≤ 1 := pow_le_one₀ hr.le hle
    calc r ^ 12 = r ^ 6 * r ^ 6 := by ring
      _ ≤ 1 * r ^ 6 := mul_le_mul_of_nonneg_right this hr6.le
      _ = r ^ 6 := one_mul _
  linarith [inv_anti₀ hr12 hpow]

private lemma pairEnergy_at_min : pairEnergy ((2 : ℝ) ^ ((1 : ℝ) / 6)) = -1 / 4 := by
  unfold pairEnergy
  have h6 : ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h12 : ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ 12 = 4 := by
    calc ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ 12 = (((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [h6]
      _ = 4 := by norm_num
  rw [h6, h12]
  norm_num

private lemma case_two (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) (hopt : IsOptimal x)
    (i j : Fin 2) (hij : i ≠ j) : 1 ≤ dist (x i) (x j) := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < dist (x i) (x j) := dist_pos.mpr (fun h => hij (hopt.1 h))
  have hE_nonneg : 0 ≤ energy x := by
    unfold energy
    rw [Fin.sum_univ_two]
    have h01 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [h01, h1, Finset.sum_singleton, Finset.sum_empty, add_zero]
    have hd : dist (x 0) (x 1) = dist (x i) (x j) := by
      fin_cases i <;> fin_cases j <;> simp_all [dist_comm]
    rw [hd]
    exact pairEnergy_nonneg_of_le_one hpos hlt.le
  let r0 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 6)
  have hr0 : 0 < r0 := Real.rpow_pos_of_pos (by norm_num) _
  let y : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    fun k => if k = 0 then 0 else EuclideanSpace.single (0 : Fin 3) r0
  have hdisty : dist (y 0) (y 1) = r0 := by
    simp [y, dist_eq_norm, abs_of_pos hr0]
  have hyinj : Function.Injective y := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      have := dist_eq_zero.mpr hab
      change dist (y 0) (y 1) = 0 at this
      rw [hdisty] at this
      linarith
    · exfalso
      have := dist_eq_zero.mpr hab.symm
      change dist (y 0) (y 1) = 0 at this
      rw [hdisty] at this
      linarith
    · rfl
  have hEy : energy y = -1 / 4 := by
    unfold energy
    rw [Fin.sum_univ_two]
    have h01 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [h01, h1, Finset.sum_singleton, Finset.sum_empty, add_zero, hdisty]
    exact pairEnergy_at_min
  linarith [hopt.2 y hyinj]

/-- Small clusters with `3 ≤ N ≤ 12` atoms (below the icosahedral shell). -/
def H1 : Prop :=
  ∀ N : ℕ, 3 ≤ N → N ≤ 12 → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3), IsOptimal x →
    ∀ i j : Fin N, i ≠ j → 1 ≤ dist (x i) (x j)

/-- Larger clusters with `13 ≤ N` atoms. -/
def H2 : Prop :=
  ∀ N : ℕ, 13 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3), IsOptimal x →
    ∀ i j : Fin N, i ≠ j → 1 ≤ dist (x i) (x j)

theorem main : H1 → H2 → type_of% @OMA.S_lennard_jones_cluster_minimal_pair_distance.main := by
  intro h1 h2 N hN x hopt i j hij
  by_cases h2N : N = 2
  · subst h2N; exact case_two x hopt i j hij
  · by_cases h12 : N ≤ 12
    · exact h1 N (by omega) h12 x hopt i j hij
    · exact h2 N (by omega) x hopt i j hij

end OMA.R_lennard_jones_cluster_minimal_pair_distance_R1
