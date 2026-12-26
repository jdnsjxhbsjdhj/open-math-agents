import Mathlib

/-!
# The trace formula over function fields: failure of the Jordan decomposition

Source: https://mathoverflow.net/questions/304531
Credit: @Kay0k1

The post asks whether there are genuine technical obstacles to running the Arthur-Selberg
trace formula over global function fields that do not occur over number fields.
One such obstacle concerns the geometric side, which is organised by Jordan decompositions
g = s u of rational elements into a semisimple part and a commuting unipotent part.
Every number field is perfect, and over a perfect field every element of GL_n has a
Jordan decomposition defined over the field. A global function field such as F_2(t)
is not perfect, and there the decomposition can fail to exist over the field.

`HasJordanDecomp f` says that f = s + n with n nilpotent, s commuting with n and s
absolutely semisimple, meaning its minimal polynomial is separable. For an invertible f
this is the same as a multiplicative decomposition f = s u with u = 1 + s⁻¹ n unipotent.

The theorem proves:
1. over every perfect field (all number fields, all finite fields) every endomorphism of a
   finite dimensional space has such a decomposition;
2. over F = F_2(t) the matrix g with rows (0, t) and (1, 0), an element of GL_2(F) with
   g² = t, has no such decomposition over F;
3. g is nevertheless semisimple over F in the sense of Mathlib (every invariant subspace
   has an invariant complement), but its minimal polynomial is not separable.
-/

namespace OMA.S_mo_304531

/-- Jordan decomposition of `f` over `K`: an absolutely semisimple part plus a commuting nilpotent part. -/
def HasJordanDecomp {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) : Prop :=
  ∃ s n : Module.End K V, IsNilpotent n ∧ (minpoly K s).Separable ∧ Commute s n ∧ f = s + n

/-- The rational function field F_2(t), a global function field. -/
abbrev F2t : Type := RatFunc (ZMod 2)

/-- The matrix with rows (0, t) and (1, 0); its square is t times the identity. -/
noncomputable def gmat : Matrix (Fin 2) (Fin 2) F2t := !![0, (RatFunc.X : F2t); 1, 0]

theorem main :
    (∀ (K V : Type) [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
        [FiniteDimensional K V] (f : Module.End K V), HasJordanDecomp f) ∧
    gmat * gmat = (RatFunc.X : F2t) • (1 : Matrix (Fin 2) (Fin 2) F2t) ∧
    ¬ HasJordanDecomp (Matrix.toLin' gmat) ∧
    Module.End.IsSemisimple (Matrix.toLin' gmat) ∧
    ¬ (minpoly F2t (Matrix.toLin' gmat)).Separable := by
  sorry

end OMA.S_mo_304531
