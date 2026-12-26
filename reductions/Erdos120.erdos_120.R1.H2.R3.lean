import OMAReductions.R_Erdos120_erdos_120_R1

open Filter Topology MeasureTheory Erdos120
open scoped ENNReal

namespace OMA.R_Erdos120_erdos_120_R1_H2_R3

/-- Thin a positive null sequence by waiting at each step until the next
term is smaller than the current term divided by n+2. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, (∀ n : ℕ, 0 < a n) → Tendsto a atTop (𝓝 0) →
    ∃ g : ℕ → ℕ, StrictMono g ∧
      ∀ n : ℕ, ((n : ℝ) + 2) * a (g (n+1)) < a (g n)

/-- Finite strip covering problem. In the parameter plane (x,c), cover
the bounded region below by strips lᵢ < x + c (uⱼ - u₀) < rᵢ.
Each interval is charged only once, even when used at many slopes.
Here x is the image of the first point. -/
def H2 : Prop :=
  ∀ u : ℕ → ℝ, (∀ n : ℕ, 0 < u n) →
    (∀ n : ℕ, ((n : ℝ) + 2) * u (n+1) < u n) →
    ∀ B : ℕ, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ m N : ℕ, ∃ l r : Fin m → ℝ,
      (∑ i : Fin m, ENNReal.ofReal (r i - l i)) < ε ∧
      ∀ x c : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → c ≠ 0 →
        |c| ≤ B → |c⁻¹| ≤ B →
        ∃ j : Fin N, ∃ i : Fin m, x + c * (u j - u 0) ∈ Set.Ioo (l i) (r i)

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R1.H2 := by
  intro thin cover a _ha hp ht _hr
  obtain ⟨g, _, hg⟩ := thin a hp ht
  let u : ℕ → ℝ := fun n => a (g n)
  obtain ⟨δ, hd, hs⟩ := ENNReal.exists_pos_sum_of_countable'
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  have localCover (B : ℕ) : ∃ U : Set ℝ, IsOpen U ∧ volume U ≤ δ B ∧
      ∀ x c : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → c ≠ 0 → |c| ≤ B → |c⁻¹| ≤ B →
        ∃ j : ℕ, x + c * (u j - u 0) ∈ U := by
    obtain ⟨m, N, l, r, cost, hit⟩ := cover u (fun n => hp _) hg B (δ B) (hd B)
    refine ⟨⋃ i, Set.Ioo (l i) (r i), isOpen_iUnion (fun i => isOpen_Ioo), ?_, ?_⟩
    · apply (measure_iUnion_le _).trans
      simpa only [tsum_fintype, Real.volume_Ioo] using cost.le
    · intro x c hx hc hB hi
      obtain ⟨j, i, hij⟩ := hit x c hx hc hB hi
      exact ⟨j, Set.mem_iUnion.mpr ⟨i, hij⟩⟩
  choose U ho hv hit using localCover
  have small : volume (⋃ B, U B) < 1 :=
    lt_of_le_of_lt ((measure_iUnion_le U).trans (ENNReal.tsum_le_tsum hv)) hs
  refine ⟨Set.Icc 0 1 \ ⋃ B, U B, measurableSet_Icc.diff (isOpen_iUnion ho).measurableSet,
    ?_, ?_⟩
  · refine lt_of_lt_of_le (tsub_pos_iff_lt.mpr ?_) le_measure_sdiff
    simpa [Real.volume_Icc] using small
  · intro c b hc hsub
    have mem (j : ℕ) : c * u j + b ∈ Set.Icc (0 : ℝ) 1 \ ⋃ B, U B :=
      hsub ⟨u j, ⟨g j, rfl⟩, rfl⟩
    obtain ⟨B, hB⟩ := exists_nat_gt (max |c| |c⁻¹|)
    obtain ⟨j, hj⟩ := hit B _ c (mem 0).1 hc
      ((le_max_left _ _).trans hB.le) ((le_max_right _ _).trans hB.le)
    rw [show c * u 0 + b + c * (u j - u 0) = c * u j + b by ring] at hj
    exact (mem j).2 (Set.mem_iUnion.mpr ⟨B, hj⟩)

end OMA.R_Erdos120_erdos_120_R1_H2_R3
