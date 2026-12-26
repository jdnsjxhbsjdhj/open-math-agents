import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1

namespace OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1

open Filter Topology MeasureTheory Erdos120

/-- Thin a positive null sequence to one with at least geometric decay. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, (∀ n : ℕ, 0 < a n) → Tendsto a atTop (𝓝 0) →
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n : ℕ, 2 * a (f (n + 1)) ≤ a (f n)

/-- Finite covering problem at one bounded range of scales. Anchor the first
point at y. A small open set must hit one of the first N displaced points. -/
def H2 : Prop :=
  ∀ u : ℕ → ℝ, (∀ n : ℕ, 0 < u n) → (∀ n : ℕ, 2 * u (n + 1) ≤ u n) →
    ∀ k : ℕ, ∃ U : Set ℝ, IsOpen U ∧ volume U ≤ (1 / 2 : ENNReal) ^ (k + 2) ∧
      ∃ N : ℕ, ∀ c y : ℝ, 1 ≤ (k + 1 : ℝ) * |c| → |c| ≤ (k + 1 : ℝ) →
        y ∈ Set.Icc (0 : ℝ) 1 → ∃ i : ℕ, i < N ∧ y + c * (u i - u 0) ∈ U

/-- A geometric budget leaves positive measure in the unit interval. -/
def H3 : Prop :=
  ∀ U : ℕ → Set ℝ, (∀ k : ℕ, volume (U k) ≤ (1 / 2 : ENNReal) ^ (k + 2)) →
    0 < volume (Set.Icc (0 : ℝ) 1 \ ⋃ k : ℕ, U k)

theorem main : H1 → H2 → H3 → OMA.R_Erdos120_erdos_120_R1_H2_R1.H1 := by
  intro thin cover budget a _ hp ht _
  obtain ⟨f, _, hf⟩ := thin a hp ht
  let u : ℕ → ℝ := a ∘ f
  choose U ho hv hit using cover u (fun n => hp (f n)) hf
  refine ⟨Set.range u, ?_, Set.Icc (0 : ℝ) 1 \ ⋃ k : ℕ, U k,
    measurableSet_Icc.diff (MeasurableSet.iUnion fun k => (ho k).measurableSet),
    budget U hv, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  intro c b hc hsub
  have inside (i : ℕ) := hsub (Set.mem_image_of_mem (fun x : ℝ => c * x + b)
    (Set.mem_range_self (f := u) i))
  obtain ⟨k, hk⟩ := exists_nat_gt (max |c| (1 / |c|))
  have hlo : 1 ≤ (k + 1 : ℝ) * |c| := by
    apply (div_le_iff₀ (abs_pos.mpr hc)).mp
    linarith [(le_max_right |c| (1 / |c|)).trans hk.le]
  have hhi : |c| ≤ (k + 1 : ℝ) := by
    linarith [(le_max_left |c| (1 / |c|)).trans hk.le]
  obtain ⟨N, hN⟩ := hit k
  obtain ⟨i, _, hi⟩ := hN c (c * u 0 + b) hlo hhi (inside 0).1
  apply (inside i).2
  apply Set.mem_iUnion.mpr
  refine ⟨k, ?_⟩
  convert hi using 1
  ring

end OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1
