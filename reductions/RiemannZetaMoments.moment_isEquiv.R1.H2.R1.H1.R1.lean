import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H2_R1_H1_R1

open Filter
open scoped Asymptotics Nat

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → RiemannZetaMoments.moment k ~[atTop]
    fun T ↦ (RiemannZetaMoments.arithmeticFactor k *
      ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) * T.log ^ (k ^ 2)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → RiemannZetaMoments.moment k ~[atTop]
    fun T ↦ (RiemannZetaMoments.arithmeticFactor k *
      ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) * T.log ^ (k ^ 2)

theorem main : H1 → H2 → OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H2_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H2_R1_H1_R1
