import Mathlib

/-!
# Functions on an infinite-dimensional odd space are sequences of alternating forms

Source: https://mathoverflow.net/questions/510716
Credit: @Kay0k1

The post asks which algebra of odd coordinates belongs to an infinite-dimensional supermanifold whose local models are Banach or
Frechet spaces, where there is no Hilbert space whose exterior algebra one could take.

The functor of points (Molotkov, Sachse) defines the model without a choice of an algebra.  For a vector space V, taken with odd parity,
the points with parameters in the Grassmann algebra L_n on n generators are the odd elements of V ⊗ L_n.  A function on the odd space V
is a map from points to L_n, for all n, which is natural for parity preserving homomorphisms L_n → L_m.

main shows that these functions are the same as arbitrary sequences of alternating k-forms on V, k = 0, 1, 2, ..., by a finite Taylor
formula.  So the algebra of odd coordinates is the product of the spaces Alt^k(V), and with a topology on V it is the product of the
spaces of continuous alternating forms.  No basis, dual space, completed tensor product or inner product is needed.  It is not the
exterior algebra of the dual of V: on smooth loops the form given by the integral of f g' (the action of a free fermion) is not a
finite combination of products of linear forms.
-/

namespace OMA.S_mo_510716

open TensorProduct Finset
open scoped ContDiff

/-- The Grassmann algebra on n generators. -/
abbrev Grassmann (n : ℕ) : Type := ExteriorAlgebra ℝ (Fin n → ℝ)

/-- The parity automorphism: it is -1 on the generators. -/
noncomputable def parity (n : ℕ) : Grassmann n →ₐ[ℝ] Grassmann n := ExteriorAlgebra.map (-LinearMap.id)

/-- Odd elements of a Grassmann algebra. -/
def IsOdd {n : ℕ} (a : Grassmann n) : Prop := parity n a = -a

/-- The points of the odd space V with parameters in the Grassmann algebra on n generators: the odd elements of V ⊗ L_n. -/
def OddPoint (V : Type) [AddCommGroup V] [Module ℝ V] (n : ℕ) : Type :=
  {x : V ⊗[ℝ] Grassmann n // (parity n).toLinearMap.lTensor V x = -x}

/-- A function on the odd space V: a map of sets on points, natural for all parity preserving homomorphisms of Grassmann algebras. -/
structure Superfunction (V : Type) [AddCommGroup V] [Module ℝ V] where
  toFun : ∀ n : ℕ, OddPoint V n → Grassmann n
  natural : ∀ {n m : ℕ} (φ : Grassmann n →ₐ[ℝ] Grassmann m), (∀ a, φ (parity n a) = parity m (φ a)) →
    ∀ (x : OddPoint V n) (y : OddPoint V m), y.1 = φ.toLinearMap.lTensor V x.1 → toFun m y = φ (toFun n x)

/-- A sequence of alternating forms, one for each degree. -/
abbrev Forms (V : Type) [AddCommGroup V] [Module ℝ V] : Type := ∀ k : ℕ, V [⋀^Fin k]→ₗ[ℝ] ℝ

/-- The finite Taylor formula: the sum over k of 1/k! times the sum over i_1, ..., i_k of
w_k(v_(i_1), ..., v_(i_k)) a_(i_1) ... a_(i_k). -/
noncomputable def taylor {V : Type} [AddCommGroup V] [Module ℝ V] (w : Forms V) {n N : ℕ} (v : Fin N → V) (a : Fin N → Grassmann n) :
    Grassmann n :=
  ∑ k ∈ range (N + 1), ((k.factorial : ℝ)⁻¹) • ∑ i : Fin k → Fin N, w k (v ∘ i) • (List.ofFn (a ∘ i)).prod

/-- The value of F at each point v_1 ⊗ a_1 + ... + v_N ⊗ a_N with odd a_i is given by the Taylor formula with coefficients w. -/
def HasCoefficients {V : Type} [AddCommGroup V] [Module ℝ V] (F : Superfunction V) (w : Forms V) : Prop :=
  ∀ (n N : ℕ) (v : Fin N → V) (a : Fin N → Grassmann n), (∀ i, IsOdd (a i)) →
    ∀ x : OddPoint V n, x.1 = ∑ i, v i ⊗ₜ[ℝ] a i → F.toFun n x = taylor w v a

/-- F is continuous in the vectors, for fixed odd parameters: each coordinate of the value is a continuous function. -/
def ContinuousInVectors {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (F : Superfunction V) : Prop :=
  ∀ (n N : ℕ) (a : Fin N → Grassmann n), (∀ i, IsOdd (a i)) → ∀ l : Grassmann n →ₗ[ℝ] ℝ,
    ∀ x : (Fin N → V) → OddPoint V n, (∀ v, (x v).1 = ∑ i, v i ⊗ₜ[ℝ] a i) → Continuous fun v => l (F.toFun n (x v))

/-- Smooth real functions with period 1. -/
def Loops : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ Function.Periodic f 1}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨contDiff_const, fun _ => rfl⟩
  smul_mem' c _ hf := ⟨contDiff_const.smul hf.1, fun t => congrArg (c * ·) (hf.2 t)⟩

theorem main :
    -- functions on the odd space V correspond bijectively to sequences of alternating forms
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V],
      (∀ F : Superfunction V, ∃! w : Forms V, HasCoefficients F w) ∧ (∀ w : Forms V, ∃! F : Superfunction V, HasCoefficients F w)) ∧
    -- if V has a topology, the continuous functions correspond to the sequences of continuous alternating forms
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (F : Superfunction V) (w : Forms V), HasCoefficients F w →
      (ContinuousInVectors F ↔ ∀ k, Continuous (w k))) ∧
    -- the integral of f g' is an alternating form on smooth loops which is not a finite combination of products of linear forms
    (∃ w : Loops [⋀^Fin 2]→ₗ[ℝ] ℝ, (∀ f g : Loops, w ![f, g] = ∫ t in (0 : ℝ)..1, f.1 t * deriv g.1 t) ∧
      ¬ ∃ (m : ℕ) (α β : Fin m → Loops →ₗ[ℝ] ℝ), ∀ f g : Loops, w ![f, g] = ∑ i, (α i f * β i g - α i g * β i f)) := by
  sorry

end OMA.S_mo_510716
