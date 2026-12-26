import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Finite simple groups of automorphisms of finite simple Lie algebras

Source: https://mathoverflow.net/questions/396317 (user203598, CC BY-SA)
Credit: @PianothShaveck

Subgroup question, with an explicit choice of split form over a finite field.
All finite simple groups work. The construction below even works without
simplicity of the group.

We use the group-algebra presentation of the Jacobson–Witt algebra W(m;1)
of Cartan type W. For m = |G| the algebra A below is the group algebra of
the elementary abelian group of rank m over the field of seven elements.
Equivalently it is the truncated polynomial algebra: send Xᵢ to [eᵢ] - 1.
These differences have seventh power zero and generate A, and both
presentations have dimension 7^m. Its derivations are the split Witt algebra.

Left translation permutes the variables, inducing automorphisms by conjugation.
We ask for subgroups as in the question, not for the full automorphism group.
-/

namespace OMA.S_mo_396317

abbrev K := ZMod 7
abbrev A (G : Type*) := AddMonoidAlgebra K (G → K)
abbrev W (G : Type*) := Derivation K (A G) (A G)

def shift {G : Type*} [Group G] (g : G) : (G → K) ≃+ (G → K) where
  toFun x i := x (g⁻¹ * i)
  invFun x i := x (g * i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' _ _ := rfl

noncomputable def perm {G : Type*} [Group G] (g : G) : A G ≃ₐ[K] A G :=
  AddMonoidAlgebra.domCongr K K (shift g)

theorem main : ∀ (G : Type*) [Group G] [Finite G] [IsSimpleGroup G],
    Module.Finite K (W G) ∧ LieAlgebra.IsSimple K (W G) ∧
    ∃ ρ : G → (W G ≃ₗ⁅K⁆ W G), Function.Injective ρ ∧
      (∀ D, ρ 1 D = D) ∧ (∀ g h D, ρ (g * h) D = ρ g (ρ h D)) ∧
      ∀ g D x, ρ g D (perm g x) = perm g (D x) := by
  sorry

end OMA.S_mo_396317
