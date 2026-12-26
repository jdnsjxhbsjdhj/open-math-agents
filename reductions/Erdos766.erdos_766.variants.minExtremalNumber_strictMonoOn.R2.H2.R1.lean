import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2_H2_R1

open SimpleGraph
open scoped SimpleGraph
open Filter SimpleGraph Fintype
open scoped SimpleGraph
open Filter SimpleGraph Fintype
open scoped SimpleGraph
open Filter SimpleGraph
open Filter SimpleGraph
open scoped SimpleGraph

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, k < l → l+1 < k^2/4 → 2*k-3 < l+1 →
    ∃ A : SimpleGraph (Fin k), A.edgeSet.ncard = l ∧ A.IsBipartite ∧
      ∀ B : SimpleGraph (Fin k), B.edgeSet.ncard = l+1 → B.IsBipartite →
        extremalNumber n A < extremalNumber n B

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, k < l → l+1 < k^2/4 → 2*k-3 < l+1 →
    ∃ A : SimpleGraph (Fin k), A.edgeSet.ncard = l ∧ A.IsBipartite ∧
      ∀ B : SimpleGraph (Fin k), B.edgeSet.ncard = l+1 → B.IsBipartite →
        extremalNumber n A < extremalNumber n B

theorem main : H1 → H2 → OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2_H2_R1
