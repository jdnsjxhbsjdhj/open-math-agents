import OMAReductions.R_Erdos743_erdos_743_R1_H2_R1

/-!
Split tail 6 ≤ n at n = 306.
-/

namespace OMA.R_Erdos743_erdos_743_R1_H2_R1_H2_R1

open SimpleGraph Erdos743 Finset
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 306 → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    (¬ ∃ c : Fin n, T n = starGraph c) →
    IsEmpty (T n ≃g pathGraph n) →
    IsPacking n (Set.Icc 2 n) T

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    (¬ ∃ c : Fin n, T n = starGraph c) →
    IsEmpty (T n ≃g pathGraph n) →
    IsPacking n (Set.Icc 2 n) T

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 306
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Erdos743_erdos_743_R1_H2_R1_H2_R1
