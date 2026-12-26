import Mathlib

/-!
# Matrices for non-split 2-descent

The input to a finite 2-descent consists of an ambient space of global
square classes, localization maps, and local Kummer images. Its Selmer
condition is membership in every local image after restriction. In chosen
bases, quotienting each local space by its Kummer image supplies the rows of
the matrix. These quotient coordinates can also be obtained from local
dual characters. The assembly of the local conditions applies equally to
split and nonsplit two-torsion.

For a concrete nonsplit case we use the curve 234446.a1, with integral
model [1,-1,0,-79,289]. The short coordinates are X = 4x−1, Y = 8y+4x.
In its cubic descent algebra the abscissas give the Kummer classes X−θ.
The second claim asks that the four displayed classes be independent modulo
squares. This tests rational points and supplies a lower bound. The global
space and local Kummer images in the general construction are descent inputs.

Source: https://mathoverflow.net/questions/512561
Curve: https://www.lmfdb.org/EllipticCurve/Q/234446/a/1
Formalization: @manolosake
-/

namespace OMA.S_mo_512561

open Module Polynomial

abbrev Two := ZMod 2
abbrev Vec (d : ℕ) := Fin d → Two

section MatrixData

variable {d v : ℕ} (m : Fin v → ℕ)
  (U : (i : Fin v) → Submodule Two (Vec (m i)))
  (res : (i : Fin v) → Vec d →ₗ[Two] Vec (m i))

abbrev Row := (i : Fin v) × Fin (finrank Two (Vec (m i) ⧸ U i))

/-- Row (i,j) evaluates coordinate j in the local quotient at place i. -/
noncomputable def localChecks : Vec d →ₗ[Two] (Row m U → Two) :=
  LinearMap.pi fun t : Row m U =>
    ((Module.finBasis Two (Vec (m t.1) ⧸ U t.1)).coord t.2).comp
      ((U t.1).mkQ.comp (res t.1))

noncomputable def descentMatrix : Matrix (Row m U) (Fin d) Two :=
  LinearMap.toMatrix' (localChecks m U res)

end MatrixData

/-- Finite global candidates may be tested against any family of local
conditions. A row is restriction followed by a local character annihilating
the local image. A finite set of such rows suffices even for infinitely
many places. The rows need not be independent. -/
def finiteCharacterPresentation : Prop :=
  ∀ (d : ℕ) (I : Type) (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module Two (V i)]
    (U : (i : I) → Submodule Two (V i))
    (res : (i : I) → Vec d →ₗ[Two] V i),
    ∃ (S : Finset (Vec d)) (place : (t : S) → I)
      (character : (t : S) → Module.Dual Two (V (place t))),
      (∀ t, U (place t) ≤ LinearMap.ker (character t)) ∧
      ∀ x, (∀ i, res i x ∈ U i) ↔ ∀ t, character t (res (place t) x) = 0

/-- The short model and its cubic 2-descent algebra. -/
noncomputable def cubic (R : Type*) [CommRing R] : R[X] := X^3 - C (1267 : R)*X + C (17230 : R)

def xs : Fin 4 → ℕ := ![23,15,19,31]
def ys : Fin 4 → ℕ := ![16,40,4,88]

noncomputable def descentValue (i : Fin 4) : AdjoinRoot (cubic ℚ) :=
  (xs i : AdjoinRoot (cubic ℚ)) - AdjoinRoot.root (cubic ℚ)

theorem main :
    finiteCharacterPresentation ∧
    (∀ (d v : ℕ) (m : Fin v → ℕ) (U : (i : Fin v) → Submodule Two (Vec (m i)))
      (res : (i : Fin v) → Vec d →ₗ[Two] Vec (m i)) (x : Vec d),
      (∀ i, res i x ∈ U i) ↔ (descentMatrix m U res).mulVec x = 0) ∧
    Irreducible (cubic ℚ) ∧
    (∀ i, (ys i : ℤ)^2 = (xs i : ℤ)^3 - 1267*(xs i : ℤ) + 17230) ∧
    (∀ S : Finset (Fin 4), S.Nonempty → ¬ IsSquare (∏ i ∈ S, descentValue i)) := by
  sorry

end OMA.S_mo_512561
