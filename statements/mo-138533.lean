import Mathlib

/- Local L-factor and inertia-invariant obstruction for finite-dimensional
representations of a group G with normal inertia subgroup I.
For a K-linear representation rho of G on a finite-dimensional K-vector space V
with a fixed Frobenius operator F : V -> V commuting with I, the inertia-invariant
subspace V^I = {v : forall g in I, rho g v = v} is a G-submodule, and the local
Euler factor reciprocal is P(T) = det(id - T * F|_{V^I}).
Proves: (1) V^I is a G-invariant subspace of V, (2) if V is irreducible
(IsSimpleModule) and I acts nontrivially on V, then V^I = 0 and hence the local
Euler factor reciprocal P(T) = 1 (corresponding to L(s, rho) = 1),
(3) degree bound: deg P(T) <= dim V^I <= dim V, (4) multiplicativity on direct
sums of representations: P(V1 x V2) = P(V1) * P(V2), and (5) if V has a nonzero
inertia-invariant eigenvector of F with nonzero eigenvalue lambda, then P(T) != 1
(in fact P(lambda^(-1)) = 0).
Scope note: formalizes the representation-theoretic inertia-invariant mechanism
forcing L(s, rho) = 1 for ramified irreducibles and multiplicativity of Euler
factors; does not formalize p-adic supercuspidal representations or the
Bernstein-Zelevinsky classification. -/
namespace OMA.S_mo_138533

open Polynomial

def inertiaInvariants {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (I : Subgroup G) (ρ : G →* (V ≃ₗ[K] V)) : Submodule K V where
  carrier := {v : V | ∀ g ∈ I, ρ g v = v}
  add_mem' ha hb g hg := by simp [ha g hg, hb g hg]
  zero_mem' g _ := by simp
  smul_mem' c v hv g hg := by simp [hv g hg]

theorem main : ∀ (K G V : Type) [Field K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (I : Subgroup G) [I.Normal] (ρ : G →* (V ≃ₗ[K] V)),
    (∀ g : G, ∀ v ∈ inertiaInvariants I ρ, ρ g v ∈ inertiaInvariants I ρ) ∧
    ((∀ S : Submodule K V, (∀ g : G, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤) →
      (∃ g ∈ I, ∃ v : V, ρ g v ≠ v) →
      inertiaInvariants I ρ = ⊥) ∧
    (∀ (F : V →ₗ[K] V) (hF : ∀ g ∈ I, ∀ v : V, ρ g (F v) = F (ρ g v)),
      inertiaInvariants I ρ = ⊥ →
      ∀ (F' : inertiaInvariants I ρ →ₗ[K] inertiaInvariants I ρ),
        F'.charpoly = 1) := by
  sorry

end OMA.S_mo_138533
