import OMAReductions.R_Erdos359_erdos_359_parts_i_R1

namespace OMA.R_Erdos359_erdos_359_parts_i_R1_H2_R1

open Finset

/-- Exclusion lemma. Blocks ending before k are ruled out by the greedy rule,
and later blocks contain a term at least A k plus another positive term. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ X k : ℕ, (((range X) ×ˢ (range X)).filter fun p : ℕ × ℕ =>
    p.1 < p.2 ∧ (∑ i ∈ Icc p.1 p.2, A i) = A k).card = 0

/-- Relative mean square concentration of the block representation counts.
The positive reference level B can depend on the cutoff X. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ D : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∃ B : ℕ, 0 < B ∧
      D * (∑ x ∈ range X, (Nat.dist ((((range X) ×ˢ (range X)).filter fun p : ℕ × ℕ =>
    p.1 < p.2 ∧ (∑ i ∈ Icc p.1 p.2, A i) = x).card) B) ^ 2) < X * B ^ 2

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_parts_i_R1.H2 := by
  intro hexcl hconc A hA M
  by_cases hM : M = 0
  · subst M
    exact ⟨0, fun m _ => by simp⟩
  obtain ⟨X₀, hX₀⟩ := hconc A hA M
  refine ⟨X₀, ?_⟩
  intro m hm
  let n := 2 ^ m
  let X := M * n
  have hX : X₀ ≤ X := calc
    X₀ ≤ m := hm
    _ ≤ n := (Nat.lt_two_pow_self).le
    _ ≤ X := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hM)
  obtain ⟨B, _, hB⟩ := hX₀ X hX
  by_contra! hsmall
  have hsub : (range n).image A ⊆ range X := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr ((hA.2.1 (mem_range.mp hi)).trans hsmall)
  let f := fun x : ℕ => (Nat.dist ((((range X) ×ˢ (range X)).filter fun p : ℕ × ℕ =>
    p.1 < p.2 ∧ (∑ i ∈ Icc p.1 p.2, A i) = x).card) B) ^ 2
  have hlower : n * B ^ 2 ≤ ∑ x ∈ range X, f x := calc
    n * B ^ 2 = ∑ i ∈ range n, f (A i) := by
      simp [f, hexcl A hA, Nat.dist]
    _ = ∑ x ∈ (range n).image A, f x :=
      (sum_image hA.2.1.injective.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by intros; exact Nat.zero_le _)
  apply (not_le_of_gt hB)
  change M * n * B ^ 2 ≤ M * _
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left M hlower

end OMA.R_Erdos359_erdos_359_parts_i_R1_H2_R1
