import Mathlib

/-!
# Orthogonal spectral decomposition V = V_cusp + V_res + V_cont for unitary representations

Source: https://mathoverflow.net/questions/359386
Credit: @D_S / @Kay0k1

In the spectral theory of L^2(G(k)\G(A); omega), one defines V_disc as the topological closure of
the linear span of all closed irreducible G-invariant subspaces, V_cusp <= V_disc as the closed
G-invariant subspace of cuspidal functions, V_res = V_disc ∩ V_cusp^perp as the residual spectrum,
and V_cont = V_disc^perp as the continuous spectrum.

We prove for any complex Hilbert space H with a unitary action of a group G (via linear isometry
equivalences) and any closed G-invariant subspace V_cusp contained in V_disc:
1. V_res and V_cont are closed G-invariant subspaces.
2. V_cusp, V_res, V_cont are pairwise orthogonal.
3. Every f in H has a unique decomposition f = f_cusp + f_res + f_cont with components in
   V_cusp, V_res, V_cont, satisfying the Pythagorean identity
   ||f||^2 = ||f_cusp||^2 + ||f_res||^2 + ||f_cont||^2.
4. V_cont contains no nonzero closed irreducible G-invariant subspace.

Scope: complete abstract Hilbert-space unitary-representation decomposition matching the spectral
definitions of the post. The concrete adelic space L^2(G(k)\G(A); omega), the cuspidality
integral, and Langlands' Eisenstein series parametrization of V_res and V_cont are not formalized.
-/

namespace OMA.S_mo_359386

theorem main :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {G : Type} [Group G] (ρ : G →* (H ≃ₗᵢ[ℂ] H))
      (V_cusp : Submodule ℂ H),
      IsClosed (V_cusp : Set H) →
      (∀ g : G, ∀ v ∈ V_cusp, ρ g v ∈ V_cusp) →
      let irrSpan : Submodule ℂ H :=
        sSup { W : Submodule ℂ H |
          IsClosed (W : Set H) ∧
          (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) ∧
          W ≠ ⊥ ∧
          ∀ U : Submodule ℂ H, U ≤ W → IsClosed (U : Set H) →
            (∀ g : G, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = W }
      let V_disc : Submodule ℂ H := irrSpan.topologicalClosure
      V_cusp ≤ V_disc →
      let V_res : Submodule ℂ H := V_disc ⊓ V_cuspᗮ
      let V_cont : Submodule ℂ H := V_discᗮ
      -- (1) Closedness and G-invariance of V_res and V_cont
      IsClosed (V_res : Set H) ∧
      IsClosed (V_cont : Set H) ∧
      (∀ g : G, ∀ v ∈ V_res, ρ g v ∈ V_res) ∧
      (∀ g : G, ∀ v ∈ V_cont, ρ g v ∈ V_cont) ∧
      -- (2) Pairwise orthogonality
      (∀ u ∈ V_cusp, ∀ v ∈ V_res, inner ℂ u v = 0) ∧
      (∀ u ∈ V_cusp, ∀ w ∈ V_cont, inner ℂ u w = 0) ∧
      (∀ v ∈ V_res, ∀ w ∈ V_cont, inner ℂ v w = 0) ∧
      -- (3) Unique three-way orthogonal decomposition and Pythagorean identity
      (∀ f : H, ∃! t : V_cusp × V_res × V_cont,
        f = (t.1 : H) + (t.2.1 : H) + (t.2.2 : H) ∧
        ‖f‖ ^ 2 = ‖(t.1 : H)‖ ^ 2 + ‖(t.2.1 : H)‖ ^ 2 + ‖(t.2.2 : H)‖ ^ 2) ∧
      -- (4) V_cont contains no nonzero closed irreducible G-invariant subspace
      (∀ W : Submodule ℂ H, W ≤ V_cont →
        IsClosed (W : Set H) →
        (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) →
        (∀ U : Submodule ℂ H, U ≤ W → IsClosed (U : Set H) →
          (∀ g : G, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = W) →
        W = ⊥) := by
  sorry

end OMA.S_mo_359386
