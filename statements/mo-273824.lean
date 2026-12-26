import Mathlib

/-!
MathOverflow 273824: the Hilbert module and the operator behind the equivariant index map of
Baum, Connes and Higson.

Setting: a discrete group G acting properly discontinuously on X, a Hilbert space H with a unitary
representation U of G and a covariant representation of C_0(X). The compactly supported vectors
form the subspace core.

Proved:
1. for compactly supported xi, eta only finitely many g satisfy (xi, U g eta) nonzero, so
   ip xi eta = sum over g of (xi, U g eta) g lies in the group algebra;
2. ip is hermitian, compatible with right translation by group elements, definite, and positive
   (the associated quadratic form on the group algebra is a square of a norm);
3. an equivariant bounded F preserving compact supports together with its adjoint is adjointable
   for ip, and the quadratic form of ip (F xi) (F xi) is at most the square of the norm of F times
   the one of ip xi xi (this is what bounds the extension of F to the completed module);
4. if c is a compactly supported cutoff function whose translates sum to one, any equivariant T is
   the finite sum over g of U g T c U g^{-1} on compactly supported vectors, and if T c has finite
   rank then T is a finite sum of elementary module operators a ↦ x (y, a). Applied to
   T = 1 - F* F this is the reason why the axioms make F invertible modulo module compacts.

Not proved: the completion over the reduced group C*-algebra, the norm limit passing from finite
rank to compact operators, nondiscrete G, and the construction of the K-theory class.
-/

namespace OMA.S_mo_273824

open scoped InnerProductSpace ZeroAtInfty

/-- Unitary representation of G together with a covariant representation of C_0(X). -/
structure Covariant (G X H : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  U : G →* (H ≃ₗᵢ[ℂ] H)
  rep : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)
  cov : ∀ (g : G) (f f' : C₀(X, ℂ)), (∀ x, f' x = f (g⁻¹ • x)) →
    ∀ v, U g (rep f v) = rep f' (U g v)

/-- Compactly supported vectors: the span of the ranges of compactly supported functions. -/
def core {G X H : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Covariant G X H) : Submodule ℂ H :=
  Submodule.span ℂ {v | ∃ (f : C₀(X, ℂ)) (w : H), HasCompactSupport f ∧ v = S.rep f w}

/-- Value at a of the quadratic form on the group algebra defined by an element b of it. -/
noncomputable def quad {G : Type} [Group G] (b a : MonoidAlgebra ℂ G) : ℂ :=
  ∑ g ∈ a.coeff.support, ∑ h ∈ a.coeff.support,
    (starRingEnd ℂ) (a.coeff g) * a.coeff h * b.coeff (g⁻¹ * h)

theorem main : ∀ (G X H : Type) [Group G] [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (S : Covariant G X H),
    (∀ g, ∀ ξ ∈ core S, S.U g ξ ∈ core S) ∧
    ∃ ip : core S → core S → MonoidAlgebra ℂ G,
      (∀ ξ η g, (ip ξ η).coeff g = ⟪(ξ : H), S.U g η⟫_ℂ) ∧
      (∀ ξ η g, (ip η ξ).coeff g = (starRingEnd ℂ) ((ip ξ η).coeff g⁻¹)) ∧
      (∀ (ξ η η' : core S) (h : G), (η' : H) = S.U h⁻¹ η →
        ip ξ η' = ip ξ η * MonoidAlgebra.single h 1) ∧
      (∀ ξ, ip ξ ξ = 0 → ξ = 0) ∧
      (∀ ξ a, quad (ip ξ ξ) a =
        ((‖∑ g ∈ a.coeff.support, a.coeff g • S.U g (ξ : H)‖ ^ 2 : ℝ) : ℂ)) ∧
      (∀ F : H →L[ℂ] H, (∀ g v, F (S.U g v) = S.U g (F v)) →
        ∀ (hF : ∀ ξ ∈ core S, F ξ ∈ core S)
          (hF' : ∀ ξ ∈ core S, ContinuousLinearMap.adjoint F ξ ∈ core S),
        (∀ ξ η : core S, ip ⟨F ξ, hF ξ ξ.2⟩ η =
          ip ξ ⟨ContinuousLinearMap.adjoint F η, hF' η η.2⟩) ∧
        (∀ (ξ : core S) a, (quad (ip ⟨F ξ, hF ξ ξ.2⟩ ⟨F ξ, hF ξ ξ.2⟩) a).re ≤
          ‖F‖ ^ 2 * (quad (ip ξ ξ) a).re)) ∧
      (∀ c : C₀(X, ℂ), HasCompactSupport c → (∀ x, ∑ᶠ g : G, c (g⁻¹ • x) = 1) →
        ∀ T : H →L[ℂ] H, (∀ g v, T (S.U g v) = S.U g (T v)) →
        (∀ ζ ∈ core S, {g : G | S.rep c (S.U g⁻¹ ζ) ≠ 0}.Finite ∧
          T ζ = ∑ᶠ g : G, S.U g (T (S.rep c (S.U g⁻¹ ζ)))) ∧
        (∀ (m : ℕ) (x y : Fin m → core S),
          (∀ v, T (S.rep c v) = ∑ i, ⟪(y i : H), v⟫_ℂ • (x i : H)) →
          ∀ ζ : core S, T ζ = ∑ i, (ip (y i) ζ).coeff.sum fun g z => z • S.U g⁻¹ (x i : H))) := by
  sorry

end OMA.S_mo_273824
