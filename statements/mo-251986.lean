import Mathlib

/-!
# Equivariant Filtered Comparison Maps and Horizontal Sections of Connections

Source: https://mathoverflow.net/questions/251986 (question body on comparing
étale Galois representations and algebraic de Rham cohomology with Hodge
filtrations and flat connections on Shimura varieties).

Algebraic core of the comparison structure:
1. For decreasing filtrations `F₁, F₂ : ℤ → Submodule K V_i` preserved by a
   comparison isomorphism `α : V₁ ≃ₗ[K] V₂` (`∀ p, Submodule.map α (F₁ p) = F₂ p`),
   `α` induces canonical linear equivalences on every graded piece
   `gr^p(V₁) ≃ₗ[K] gr^p(V₂)`.
2. If `α` is equivariant for group actions `ρ₁, ρ₂ : G →* (V_i ≃ₗ[K] V_i)` that
   preserve the filtrations, the induced graded equivalences are `G`-equivariant.
3. For a finite-dimensional filtered space with `F 0 = ⊤` and `F (N + 1) = ⊥`,
   the dimensions of the graded pieces sum to `Module.finrank K V` (Hodge-to-de
   Rham dimension count).
4. For a `k`-linear connection `∇ : V →ₗ[k] V` over a `k`-algebra `A` with
   derivation `D : A →ₗ[k] A` satisfying `∇(a • v) = a • ∇ v + D a • v`,
   horizontal sections `ker ∇` form a `k`-subspace preserved by every `A`-linear
   endomorphism commuting with `∇`.

What is not formalized: Milne's local systems `V_ℓ` on `Sh(G, X)_{ét}`,
automorphic vector bundles `V(ξ)`, or Faltings' `p`-adic comparison theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_251986

theorem main : ∀ (K : Type) [Field K] (G : Type) [Group G] (V₁ V₂ : Type) [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] (F₁ : ℤ → Submodule K V₁) (F₂ : ℤ → Submodule K V₂) (α : V₁ ≃ₗ[K] V₂) (ρ₁ : G →* (V₁ ≃ₗ[K] V₁)) (ρ₂ : G →* (V₂ ≃ₗ[K] V₂)) (_ : Antitone F₁) (_ : Antitone F₂) (hmap : ∀ p : ℤ, Submodule.map α.toLinearMap (F₁ p) = F₂ p) (hρ₁ : ∀ g : G, ∀ p : ℤ, Submodule.map (ρ₁ g).toLinearMap (F₁ p) = F₁ p) (hρ₂ : ∀ g : G, ∀ p : ℤ, Submodule.map (ρ₂ g).toLinearMap (F₂ p) = F₂ p), (∀ (g : G) (v : V₁), α (ρ₁ g v) = ρ₂ g (α v)) → (∀ p : ℤ, ∃ (e : (F₁ p ⧸ (F₁ (p + 1)).comap (F₁ p).subtype) ≃ₗ[K] (F₂ p ⧸ (F₂ (p + 1)).comap (F₂ p).subtype)), (∀ x : F₁ p, e (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨α x.1, (SetLike.ext_iff.mp (hmap p) _).mp ⟨x.1, x.2, rfl⟩⟩) ∧ (∀ (g : G) (x : F₁ p), e (Submodule.Quotient.mk ⟨ρ₁ g x.1, (SetLike.ext_iff.mp (hρ₁ g p) _).mp ⟨x.1, x.2, rfl⟩⟩) = Submodule.Quotient.mk ⟨ρ₂ g (α x.1), (SetLike.ext_iff.mp (hρ₂ g p) _).mp ⟨α x.1, (SetLike.ext_iff.mp (hmap p) _).mp ⟨x.1, x.2, rfl⟩, rfl⟩⟩)) ∧ (FiniteDimensional K V₁ → ∀ N : ℕ, F₁ 0 = ⊤ → F₁ (N + 1 : ℤ) = ⊥ → ∑ p ∈ Finset.range (N + 1), Module.finrank K (F₁ p ⧸ (F₁ (p + 1)).comap (F₁ p).subtype) = Module.finrank K V₁) ∧ (∀ (A : Type) [CommRing A] [Algebra K A] (D : A →ₗ[K] A) (M : Type) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] (nabla : M →ₗ[K] M) (f : M →ₗ[A] M), (∀ (a : A) (m : M), nabla (a • m) = a • nabla m + D a • m) → (∀ m : M, nabla (f m) = f (nabla m)) → ∀ m ∈ LinearMap.ker nabla, f m ∈ LinearMap.ker nabla) := by sorry

end OMA.S_mo_251986
