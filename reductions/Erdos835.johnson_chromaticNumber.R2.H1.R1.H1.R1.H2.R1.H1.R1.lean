import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1

/-!
Split H1 interval 16 ≤ k at k = 316.
-/

namespace OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1_H1_R1

open Classical
open Finset SimpleGraph

def H1 : Prop :=
  ∀ k : ℕ, 16 ≤ k → k ≤ 316 → (k + 1).Prime →
    ¬ ∃ C : Finset (Fin (2*k)) → Fin (k+1),
      (∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → C S ≠ C T) ∧
      (∀ S, S.card = k → C Sᶜ = C S)

def H2 : Prop :=
  ∀ k : ℕ, 316 < k → (k + 1).Prime →
    ¬ ∃ C : Finset (Fin (2*k)) → Fin (k+1),
      (∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → C S ≠ C T) ∧
      (∀ S, S.card = k → C Sᶜ = C S)

theorem main : H1 → H2 → OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 316
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1_H1_R1
