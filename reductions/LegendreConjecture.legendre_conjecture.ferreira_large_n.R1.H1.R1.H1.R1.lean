import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
A discrete Fejer smoothing reduction of the short-interval von Mangoldt lower bound
`LegendreConjecture.legendre_conjecture.ferreira_large_n.R1.H1.R1.H1`.
We express the second finite difference of the integrated Chebyshev function
`psi_1(N) = sum_{u <= N} sum_{k <= u} Lambda(k)` as a triangular-weighted von Mangoldt sum
on `(x, x + 2h]`, bound the triangular weights by `h`, and reduce the prime-indexed
square-root inequality to a uniform lower bound on the second finite difference of the
integrated Chebyshev error `psi_1(N) - N^2 / 2` across square blocks `[m^2, (m + 1)^2)`.
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H1_R1

/-- Uniform lower bound on the second finite difference of the integrated Chebyshev error
`psi_1(N) - N^2 / 2` across consecutive square blocks `[m^2, (m + 1)^2)` for large `m`. -/
def H1 : Prop := ∀ᶠ m : ℕ in Filter.atTop, ∀ x ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2),
  -(((m : ℝ) ^ 2) / 3) <
    ((∑ u ∈ Finset.Iic (x + 2 * m), ∑ k ∈ Finset.Iic u, ArithmeticFunction.vonMangoldt k) -
      ((x + 2 * m : ℕ) : ℝ) ^ 2 / 2) -
    2 * ((∑ u ∈ Finset.Iic (x + m), ∑ k ∈ Finset.Iic u, ArithmeticFunction.vonMangoldt k) -
      ((x + m : ℕ) : ℝ) ^ 2 / 2) +
    ((∑ u ∈ Finset.Iic x, ∑ k ∈ Finset.Iic u, ArithmeticFunction.vonMangoldt k) -
      (x : ℝ) ^ 2 / 2)

/-- Exact discrete Fejer identity: the second finite difference of the integrated Chebyshev
function equals the triangular-weighted von Mangoldt sum on `(x, x + 2h]`. -/
def H2 : Prop := ∀ x h : ℕ,
  (∑ u ∈ Finset.Iic (x + 2 * h), ∑ k ∈ Finset.Iic u, ArithmeticFunction.vonMangoldt k) -
  2 * (∑ u ∈ Finset.Iic (x + h), ∑ k ∈ Finset.Iic u, ArithmeticFunction.vonMangoldt k) +
  (∑ u ∈ Finset.Iic x, ∑ k ∈ Finset.Iic u, ArithmeticFunction.vonMangoldt k) =
    ∑ k ∈ Finset.Ioc x (x + 2 * h),
      ((min (k - x - 1) (x + 2 * h + 1 - k) : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt k

/-- The triangular Fejer weights on `(x, x + 2h]` never exceed `h`, so the weighted
von Mangoldt sum is at most `h` times the unweighted sum on `(x, x + 2h]`. -/
def H3 : Prop := ∀ x h : ℕ,
  ∑ k ∈ Finset.Ioc x (x + 2 * h),
    ((min (k - x - 1) (x + 2 * h + 1 - k) : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt k ≤
  (h : ℝ) * ∑ k ∈ Finset.Ioc x (x + 2 * h), ArithmeticFunction.vonMangoldt k

theorem main : H1 → H2 → H3 →
    OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 h1
  let M0 : ℕ := max M 4
  have hp_tendsto : Filter.Tendsto (fun n : ℕ => n.nth Nat.Prime) Filter.atTop Filter.atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hev : ∀ᶠ n : ℕ in Filter.atTop, M0 ^ 2 ≤ n.nth Nat.Prime :=
    hp_tendsto.eventually (Filter.eventually_ge_atTop (M0 ^ 2))
  unfold OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H1
  filter_upwards [hev] with n hn
  let p : ℕ := n.nth Nat.Prime
  let m : ℕ := p.sqrt
  have hm_ge_M0 : M0 ≤ m := by
    exact Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have hm_ge_M : M ≤ m := le_trans (le_max_left M 4) hm_ge_M0
  have hm_ge_4 : 4 ≤ m := le_trans (le_max_right M 4) hm_ge_M0
  have hp_mem : p ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2) := by
    refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
    · simpa [sq] using Nat.sqrt_le p
    · simpa [sq] using Nat.lt_succ_sqrt p
  have herr := hM m hm_ge_M p hp_mem
  have hquad :
      (((p + 2 * m : ℕ) : ℝ) ^ 2 / 2) - 2 * (((p + m : ℕ) : ℝ) ^ 2 / 2) + ((p : ℝ) ^ 2 / 2) =
        (m : ℝ) ^ 2 := by
    push_cast
    ring
  have hd2_gt : 2 / 3 * (m : ℝ) ^ 2 <
      (∑ u ∈ Finset.Iic (p + 2 * m), ∑ k ∈ Finset.Iic u, ArithmeticFunction.vonMangoldt k) -
      2 * (∑ u ∈ Finset.Iic (p + m), ∑ k ∈ Finset.Iic u, ArithmeticFunction.vonMangoldt k) +
      (∑ u ∈ Finset.Iic p, ∑ k ∈ Finset.Iic u, ArithmeticFunction.vonMangoldt k) := by
    linarith
  have hd2_le :
      (∑ u ∈ Finset.Iic (p + 2 * m), ∑ k ∈ Finset.Iic u, ArithmeticFunction.vonMangoldt k) -
      2 * (∑ u ∈ Finset.Iic (p + m), ∑ k ∈ Finset.Iic u, ArithmeticFunction.vonMangoldt k) +
      (∑ u ∈ Finset.Iic p, ∑ k ∈ Finset.Iic u, ArithmeticFunction.vonMangoldt k) ≤
        (m : ℝ) * ∑ k ∈ Finset.Ioc p (p + 2 * m), ArithmeticFunction.vonMangoldt k := by
    rw [h2 p m]
    exact h3 p m
  have hmul : 2 / 3 * (m : ℝ) ^ 2 <
      (m : ℝ) * ∑ k ∈ Finset.Ioc p (p + 2 * m), ArithmeticFunction.vonMangoldt k :=
    lt_of_lt_of_le hd2_gt hd2_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsum_gt : 2 / 3 * (m : ℝ) <
      ∑ k ∈ Finset.Ioc p (p + 2 * m), ArithmeticFunction.vonMangoldt k := by
    nlinarith
  have hsqrt_lt : Real.sqrt (p : ℝ) < (m : ℝ) + 1 := by
    have hlt_nat : p < (m + 1) ^ 2 := (Finset.mem_Ico.mp hp_mem).2
    have hlt_real : (p : ℝ) < ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hlt_nat
    rw [Real.sqrt_lt' (by positivity)]
    exact hlt_real
  have hm_ge_4_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_4
  have hfinal : Real.sqrt (p : ℝ) / 2 < 2 / 3 * (m : ℝ) := by linarith
  exact lt_trans hfinal hsum_gt

end OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H1_R1
