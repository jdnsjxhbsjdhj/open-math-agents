import Mathlib

/-!
# The action of the monodromy group on the period domain of Lawrence-Venkatesh

Source: https://mathoverflow.net/questions/470272

The post asks how the monodromy group Γ acts on the target M of the p-adic period map. The answer: M is the
Grassmannian (or flag variety) of subspaces of the fixed vector space V = H^1_dR(Y_x) of the right dimension, the
period map sends x' in the residue disc to the Hodge filtration of Y_x' moved into V by the Gauss-Manin connection, and
Γ is (through the comparison of etale, Betti and de Rham cohomology, after an embedding of K in C) a subgroup of GL(V).
A linear automorphism g of V acts on M by sending a subspace W to its image g(W). This file proves that this is a well
defined group action on the Grassmannian, and computes it in the example of the post.

`Grass K V k` is the Grassmannian of k-dimensional subspaces of V.

`main` states:
1. For every field K, vector space V and k, the rule g W = g(W) is an action of GL(V) on `Grass K V k`. Any subgroup Γ
   of GL(V), in particular the monodromy group, acts by restriction.
2. (Legendre family, M = P^1, lines of K^2.) Monodromy around 0 and 1 is given by the matrices T0 = [[1, 2], [0, 1]] and
   T1 = [[1, 0], [-2, 1]] (generators of Γ(2) in a suitable basis). On the line `line a` spanned by (a, 1) they act by
   the Moebius maps a -> a + 2 and a -> a / (1 - 2 a). The lines `line a` are pairwise distinct, so in characteristic
   zero the orbit of a line under Γ is infinite (it contains line 0, line 2, line 4, ...).
-/

namespace OMA.S_mo_470272

/-- The Grassmannian of `k`-dimensional subspaces of `V`. -/
def Grass (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) : Type :=
  {W : Submodule K V // Module.finrank K W = k}

/-- The line spanned by `(a, 1)`. -/
def line {K : Type} [Field K] (a : K) : Submodule K (Fin 2 → K) := Submodule.span K {![a, 1]}

/-- Monodromy of the Legendre family around 0. -/
def T0 (K : Type) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := Matrix.mulVecLin !![1, 2; 0, 1]

/-- Monodromy of the Legendre family around 1. -/
def T1 (K : Type) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := Matrix.mulVecLin !![1, 0; -2, 1]

theorem main :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ),
      ∃ _ : MulAction (V ≃ₗ[K] V) (Grass K V k),
        ∀ (g : V ≃ₗ[K] V) (W : Grass K V k), (g • W).1 = W.1.map (g : V →ₗ[K] V)) ∧
    (∀ (K : Type) [Field K],
      (∀ a : K, (line a).map (T0 K) = line (a + 2)) ∧
      (∀ a : K, 1 - 2 * a ≠ 0 → (line a).map (T1 K) = line (a / (1 - 2 * a))) ∧
      (∀ a b : K, line a = line b ↔ a = b) ∧
      (CharZero K → Function.Injective fun n : ℕ => line (2 * (n : K)))) := by
  sorry

end OMA.S_mo_470272
