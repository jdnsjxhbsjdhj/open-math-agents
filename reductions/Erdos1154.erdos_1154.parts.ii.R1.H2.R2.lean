import OMAReductions.R_Erdos1154_erdos_1154_parts_ii_R1

namespace OMA.R_Erdos1154_erdos_1154_parts_ii_R1_H2_R2

open scoped ENNReal NNReal
open Set MeasureTheory

/-- An increasing sequence need only absorb operations at the next stage. -/
def H1 : Prop :=
  ∀ S : ℕ → Set ℝ, Monotone S → 0 ∈ S 0 → 1 ∈ S 0 →
    (∀ (n : ℕ), ∀ x ∈ S n, ∀ y ∈ S n,
      x + y ∈ S (n+1) ∧ x * y ∈ S (n+1) ∧ -x ∈ S (n+1) ∧ x⁻¹ ∈ S (n+1)) →
    ∃ K : Subfield ℝ, (K : Set ℝ) = ⋃ n : ℕ, S n

/-- Construct a large seed and successive enlargements with finite
Hausdorff measure above the threshold, without uniform bounds in n. -/
def H2 : Prop :=
  ∀ a ∈ Ioo (0 : ℝ≥0∞) 1, ∃ S : ℕ → Set ℝ, a ≤ dimH (S 0) ∧
    Monotone S ∧ 0 ∈ S 0 ∧ 1 ∈ S 0 ∧
    (∀ (n : ℕ), ∀ x ∈ S n, ∀ y ∈ S n,
      x + y ∈ S (n+1) ∧ x * y ∈ S (n+1) ∧ -x ∈ S (n+1) ∧ x⁻¹ ∈ S (n+1)) ∧
    ∀ (n : ℕ) (d : ℝ≥0), a < (d : ℝ≥0∞) → μH[d] (S n) ≠ ∞

theorem assembly : H1 := by
  intro S inc h0 h1 step
  let U := ⋃ n : ℕ, S n
  have combine (x y : ℝ) (hx : x ∈ U) (hy : y ∈ U) (z : ℝ)
      (hz : z = x + y ∨ z = x * y ∨ z = -x ∨ z = x⁻¹) : z ∈ U := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    apply mem_iUnion.mpr
    refine ⟨max i j + 1, ?_⟩
    obtain ⟨hp, hm, hn, hi'⟩ := step (max i j) x (inc (le_max_left i j) hi)
      y (inc (le_max_right i j) hj)
    rcases hz with rfl | rfl | rfl | rfl
    · exact hp
    · exact hm
    · exact hn
    · exact hi'
  exact ⟨{
    carrier := U
    zero_mem' := mem_iUnion.mpr ⟨0, h0⟩
    one_mem' := mem_iUnion.mpr ⟨0, h1⟩
    add_mem' := fun {x y} hx hy => combine x y hx hy _ (Or.inl rfl)
    mul_mem' := fun {x y} hx hy => combine x y hx hy _ (Or.inr (Or.inl rfl))
    neg_mem' := fun {x} hx => combine x x hx hx _ (Or.inr (Or.inr (Or.inl rfl)))
    inv_mem' := fun {x} hx => combine x x hx hx _ (Or.inr (Or.inr (Or.inr rfl)))
  }, rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos1154_erdos_1154_parts_ii_R1.H2 := by
  intro h1 h2 a ha
  obtain ⟨S, hs, inc, hz, ho, step, bound⟩ := h2 a ha
  obtain ⟨K, hK⟩ := h1 S inc hz ho step
  refine ⟨K, ?_⟩
  rw [hK]
  apply le_antisymm
  · rw [dimH_iUnion]
    exact iSup_le fun n => dimH_le fun d hd => le_of_not_gt fun h => bound n d h hd
  · apply hs.trans
    apply dimH_mono
    intro x hx
    exact mem_iUnion.mpr ⟨0, hx⟩

end OMA.R_Erdos1154_erdos_1154_parts_ii_R1_H2_R2
