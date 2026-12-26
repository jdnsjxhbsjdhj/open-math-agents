import Mathlib

/-!
# The Iwahori-level type for a principal series component of GL_2 meets N in N(O)

Source: https://mathoverflow.net/questions/159005
Credit: @Kay0k1

Model case of the question for G = GL_2, M the diagonal torus, P the upper triangular Borel.
For a commutative ring R (playing the role of O_F) and an ideal I (a power of the maximal
ideal), let J be the matrices over R with lower-left entry in I; types for the components
[T, chi_1 x chi_2] are (J, chi) with chi(g) = chi_1(g_00) chi_2(g_11).
(1) J is closed under products and the diagonal entries are multiplicative modulo I, so chi
is a character whenever chi_1, chi_2 are trivial on 1 + I. (2) J is closed under matrix
inverse. (3) Every upper unipotent matrix over R lies in J: J meets N in all of N(R), which
is the property asked for. (4) A lower unipotent matrix lies in J exactly when its entry is
in I (Iwahori factorisation shape). (5) Conjugating by diag(t,1) rescales the entry of an
upper unipotent by t, so conjugate types can meet N in a different lattice.
Scope: GL_2 and the torus only; general GL_n, simple and semisimple types and supercuspidal
sigma on a non-split Levi are not formalized. Flag: model case, not a full answer.
-/

namespace OMA.S_mo_159005

theorem main :
    ∀ (R : Type) [CommRing R] (I : Ideal R),
      (∀ g g' : Matrix (Fin 2) (Fin 2) R, g 1 0 ∈ I → g' 1 0 ∈ I →
        (g * g') 1 0 ∈ I ∧ (g * g') 0 0 - g 0 0 * g' 0 0 ∈ I ∧
          (g * g') 1 1 - g 1 1 * g' 1 1 ∈ I) ∧
      (∀ g : Matrix (Fin 2) (Fin 2) R, IsUnit g.det → g 1 0 ∈ I → (g⁻¹) 1 0 ∈ I) ∧
      (∀ x : R, (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ I) ∧
      (∀ y : R, (!![1, 0; y, 1] : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ I ↔ y ∈ I) ∧
      (∀ t x : R, (!![t, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) * !![1, x; 0, 1]
          = !![1, t * x; 0, 1] * !![t, 0; 0, 1]) := by
  sorry

end OMA.S_mo_159005
