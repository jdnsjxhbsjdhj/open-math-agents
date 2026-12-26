import Mathlib

/-!
The graph closure of the intersection map is the incidence variety.
Every triple (V', V'', W) with W inside V' ∩ V'' and dim W the expected intersection dimension is a limit of transverse pairs: there is a nilpotent ψ vanishing on W such that V' ∩ (1+tψ)V'' = W for all t ≠ 0. Pairs containing a given W correspond to pairs of subspaces of V/W, so the incidence variety is a product of Grassmannian bundles over Gr(W).
Limits: Smoothness, a factorization into blow-ups with smooth centres and Chow rings are not formalized.
-/

open Module Submodule

namespace OMA.S_mo_83193

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A B W : Submodule K V), W ≤ A → W ≤ B →
    finrank K W + finrank K V = finrank K A + finrank K B →
    (∃ ψ : V →ₗ[K] V, ψ ∘ₗ ψ = 0 ∧ (∀ w ∈ W, ψ w = 0) ∧
      ∀ t : K, Function.Bijective (LinearMap.id + t • ψ : V →ₗ[K] V) ∧
        W ≤ B.map (LinearMap.id + t • ψ) ∧
        finrank K (B.map (LinearMap.id + t • ψ)) = finrank K B ∧
        (t ≠ 0 → A ⊓ B.map (LinearMap.id + t • ψ) = W)) ∧
    (∃ e : {C : Submodule K V // W ≤ C} ≃o Submodule K (V ⧸ W),
      ∀ C, finrank K (e C) + finrank K W = finrank K C.1) := by
  sorry

end OMA.S_mo_83193
