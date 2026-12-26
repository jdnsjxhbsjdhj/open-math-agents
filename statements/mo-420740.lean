import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic

/-!
Source: https://mathoverflow.net/questions/420740
Credit: @Kay0k1

The finite presentation obstruction for maps of Eilenberg-Mac Lane
spectra of fields. In this case the graded base change condition is
automatic. We prove the algebraic part of the ind-etale counterexample:
every finite subset of a separable extension lies in a finite etale
intermediate field, yet the whole extension is etale exactly in finite
degree. In particular the algebraic closure of any finite field gives
a formally etale, locally finite etale, non-etale example.

The spectral interpretation uses that TAQ vanishes for etale maps and
commutes with filtered colimits with base change. Those spectral facts
are not formalized; formal etaleness is not defined here as TAQ vanishing.
-/
namespace OMA.S_mo_420740

def IndFiniteEtale (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ s : Finset L, ∃ E : IntermediateField K L,
    (∀ x ∈ s, x ∈ E) ∧ Module.Finite K E ∧ Algebra.Etale K E

theorem main :
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L],
      IndFiniteEtale K L ∧ (Algebra.Etale K L ↔ Module.Finite K L)) ∧
    (∀ (K : Type) [Field K] [Finite K],
      IndFiniteEtale K (AlgebraicClosure K) ∧
      Algebra.FormallyEtale K (AlgebraicClosure K) ∧
      ¬ Algebra.Etale K (AlgebraicClosure K)) := by
  sorry

end OMA.S_mo_420740
