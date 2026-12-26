import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1

/-!
Split tail 3 ≤ k at k = 10.
-/

namespace OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 10 → ∀ s : ℕ, 2 ≤ s → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∃ G : SimpleGraph (Fin (t ^ (k * s))), ((2 * k - 1 : ℕ) : ℕ∞) < G.egirth ∧ ((t ^ (s - 1) : ℕ) : ℕ∞) ≤ G.chromaticNumber

def H2 : Prop :=
  ∀ k : ℕ, 10 < k → ∀ s : ℕ, 2 ≤ s → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∃ G : SimpleGraph (Fin (t ^ (k * s))), ((2 * k - 1 : ℕ) : ℕ∞) < G.egirth ∧ ((t ^ (s - 1) : ℕ) : ℕ∞) ≤ G.chromaticNumber

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 10
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1_H2_R1
