import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H1_R1_H2

private lemma sum_Iic_sub_sum_Iic (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ u ∈ Finset.Iic b, g u) - (∑ u ∈ Finset.Iic a, g u) = ∑ u ∈ Finset.Ioc a b, g u := by
  have hunion : Finset.Iic a ∪ Finset.Ioc a b = Finset.Iic b := by
    ext u
    simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Iic a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_Iic, Finset.mem_Ioc] at hu1 hu2
    omega
  rw [← hunion, Finset.sum_union hdisj]
  ring

private lemma sum_Ioc_shift (g : ℕ → ℝ) (a h : ℕ) :
    ∑ u ∈ Finset.Ioc a (a + h), g u = ∑ j ∈ Finset.Icc 1 h, g (a + j) := by
  symm
  refine Finset.sum_bij (fun j _ => a + j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hj ⊢
    omega
  · intro j1 _ j2 _ heq
    omega
  · intro u hu
    simp only [Finset.mem_Ioc] at hu
    refine ⟨u - a, ?_, by omega⟩
    simp only [Finset.mem_Icc]
    omega
  · intro j _
    rfl

private lemma filter_card_eq_min (x h k : ℕ) (hk : k ∈ Finset.Ioc x (x + 2 * h)) :
    ((Finset.Icc 1 h).filter (fun j => x + j < k ∧ k ≤ x + h + j)).card =
      min (k - x - 1) (x + 2 * h + 1 - k) := by
  have hkb := Finset.mem_Ioc.mp hk
  by_cases hle : k ≤ x + h + 1
  · have hfilt : (Finset.Icc 1 h).filter (fun j => x + j < k ∧ k ≤ x + h + j) =
        Finset.Icc 1 (k - x - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  · have hfilt : (Finset.Icc 1 h).filter (fun j => x + j < k ∧ k ≤ x + h + j) =
        Finset.Icc (k - x - h) h := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega

private lemma second_diff_eq_fejer (f : ℕ → ℝ) (x h : ℕ) :
    (∑ u ∈ Finset.Iic (x + 2 * h), ∑ k ∈ Finset.Iic u, f k) -
    2 * (∑ u ∈ Finset.Iic (x + h), ∑ k ∈ Finset.Iic u, f k) +
    (∑ u ∈ Finset.Iic x, ∑ k ∈ Finset.Iic u, f k) =
      ∑ k ∈ Finset.Ioc x (x + 2 * h),
        ((min (k - x - 1) (x + 2 * h + 1 - k) : ℕ) : ℝ) * f k := by
  let ψ : ℕ → ℝ := fun u => ∑ k ∈ Finset.Iic u, f k
  have hsplit :
      (∑ u ∈ Finset.Iic (x + 2 * h), ψ u) -
      2 * (∑ u ∈ Finset.Iic (x + h), ψ u) +
      (∑ u ∈ Finset.Iic x, ψ u) =
        ((∑ u ∈ Finset.Iic (x + 2 * h), ψ u) - (∑ u ∈ Finset.Iic (x + h), ψ u)) -
        ((∑ u ∈ Finset.Iic (x + h), ψ u) - (∑ u ∈ Finset.Iic x, ψ u)) := by
    ring
  rw [hsplit]
  rw [sum_Iic_sub_sum_Iic ψ (by omega : x + h ≤ x + 2 * h)]
  rw [sum_Iic_sub_sum_Iic ψ (by omega : x ≤ x + h)]
  have h1 : ∑ u ∈ Finset.Ioc (x + h) (x + 2 * h), ψ u =
      ∑ j ∈ Finset.Icc 1 h, ψ (x + h + j) := by
    have heq : x + 2 * h = (x + h) + h := by omega
    rw [heq]
    exact sum_Ioc_shift ψ (x + h) h
  rw [h1, sum_Ioc_shift ψ x h, ← Finset.sum_sub_distrib]
  have hinner : ∀ j ∈ Finset.Icc 1 h,
      ψ (x + h + j) - ψ (x + j) =
        ∑ k ∈ Finset.Ioc x (x + 2 * h),
          if x + j < k ∧ k ≤ x + h + j then f k else 0 := by
    intro j hj
    have hjb := Finset.mem_Icc.mp hj
    dsimp [ψ]
    rw [sum_Iic_sub_sum_Iic f (by omega : x + j ≤ x + h + j)]
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [filter_card_eq_min x h k hk]

end OMA.P_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H1_R1.H2 := by
  intro x h
  exact OMA.P_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H1_R1_H2.second_diff_eq_fejer
    ArithmeticFunction.vonMangoldt x h
