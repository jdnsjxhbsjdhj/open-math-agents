import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1

/-!
Split H1 interval 3 ≤ g at g = 303.
-/

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1_H1_R1

open Filter Real Set AdditiveCombinatorics

def H1 : Prop :=
  ∀ g : ℕ, 3 ≤ g → g ≤ 303 → ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 2 * g) →
    ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
      (fun n ↦ ((A ∩ Icc 1 n).ncard : ℝ))) →
    (∀ d : ℕ, 0 < d →
      ¬ ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
        (fun n ↦ (({x : ℕ | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 n).ncard : ℝ)))) →
    (fun n : ℕ ↦ ((({x : ℕ | ∃ m : ℕ, Odd m ∧ sumRep A m = 2 * g ∧
      ∃ y : ℕ, x + y = m ∧ x ∈ A ∧ y ∈ A ∧
        ∀ z w : ℕ, z + w = m → z ∈ A → w ∈ A → x ≤ z} ∩ Icc 1 n).ncard : ℝ))) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ))

def H2 : Prop :=
  ∀ g : ℕ, 303 < g → ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 2 * g) →
    ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
      (fun n ↦ ((A ∩ Icc 1 n).ncard : ℝ))) →
    (∀ d : ℕ, 0 < d →
      ¬ ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
        (fun n ↦ (({x : ℕ | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 n).ncard : ℝ)))) →
    (fun n : ℕ ↦ ((({x : ℕ | ∃ m : ℕ, Odd m ∧ sumRep A m = 2 * g ∧
      ∃ y : ℕ, x + y = m ∧ x ∈ A ∧ y ∈ A ∧
        ∀ z w : ℕ, z + w = m → z ∈ A → w ∈ A → x ≤ z} ∩ Icc 1 n).ncard : ℝ))) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 g hlo
  by_cases hle : g ≤ 303
  · exact h1 g hlo hle
  · exact h2 g (by omega)

end OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1_H1_R1
