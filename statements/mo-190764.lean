import Mathlib

/- Generic point model of the pencil bound. For forms embedded in a two-dimensional space over an extension field, distinct maximal wedge-zero spaces are disjoint and their dimensions sum to at most irregularity. The geometric correspondence and existence are external. -/
namespace OMA.S_mo_190764

open Module

def det2 {K : Type} [Field K] (x y : K × K) := x.1*y.2 - x.2*y.1

def pencil {V K : Type} [AddCommGroup V] [Module ℂ V] [Field K]
    (e : V → K × K) (U : Submodule ℂ V) : Prop :=
  ∀ x, x ∈ U ↔ ∀ y ∈ U, det2 (e x) (e y) = 0

theorem main : ∀ (V K : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Field K] (e : V → K × K), (∀ x, e x = 0 → x = 0) →
    ∀ U W : Submodule ℂ V, pencil e U → pencil e W → U ≠ W →
    U ⊓ W = ⊥ ∧ finrank ℂ U + finrank ℂ W ≤ finrank ℂ V := by
  sorry

end OMA.S_mo_190764
