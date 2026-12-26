import Mathlib

/-!
# Which C-infinity rings can be represented on a Hilbert space

Source: https://mathoverflow.net/questions/492804

The question asks for a connection between C-infinity schemes and spectral triples. A finitely
generated C-infinity ring is a quotient of the algebra of smooth functions on R^n by an ideal I.
The first datum of a spectral triple is a faithful representation of the algebra of coordinates
by bounded operators on a complex Hilbert space, real elements acting by self-adjoint operators.

The theorem determines exactly which finitely generated C-infinity rings admit this datum: those
for which I is the ideal of all smooth functions vanishing on some compact subset of R^n. Hence a
spectral triple can only see the smooth functions on a compact, possibly very singular, subset of
a Euclidean space, and never nilpotent or other infinitesimal structure of a C-infinity scheme.
No continuity of the representation is assumed. The Dirac operator is not part of the statement:
the forward direction holds for every spectral triple because it does not use the operator, and
the converse constructs only the representation.
-/

namespace OMA.S_mo_492804

open scoped ContDiff

/-- Euclidean space. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The free C-infinity ring on n generators: smooth real functions on R^n. -/
def Smooth (n : ℕ) : Subalgebra ℝ (Space n → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) := hf.mul hg
  add_mem' {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) := hf.add hg
  algebraMap_mem' c := (contDiff_const : ContDiff ℝ ∞ fun _ : Space n => c)

/-- The ideal of smooth functions vanishing on a set. -/
def vanishing {n : ℕ} (K : Set (Space n)) : Ideal (Smooth n) where
  carrier := {f | ∀ x ∈ K, f.1 x = 0}
  add_mem' {f g} hf hg x hx := by
    change f.1 x + g.1 x = 0
    rw [hf x hx, hg x hx, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' f g hg x hx := by
    change f.1 x * g.1 x = 0
    rw [hg x hx, mul_zero]

/-- A faithful representation of a real algebra by bounded self-adjoint operators on some complex
Hilbert space. -/
def HasFaithfulRep (A : Type) [CommRing A] [Algebra ℝ A] : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (π : A →ₐ[ℝ] (H →L[ℂ] H)), (∀ a, IsSelfAdjoint (π a)) ∧ Function.Injective π

theorem main :
    ∀ (n : ℕ) (I : Ideal (Smooth n)),
      HasFaithfulRep (Smooth n ⧸ I) ↔ ∃ K : Set (Space n), IsCompact K ∧ I = vanishing K := by
  sorry

end OMA.S_mo_492804
