import Mathlib

/-!
MathOverflow 230695: C*-algebras which are quantizations of compact symplectic manifolds.

Scope: the basic analytic obstruction that shapes any C*-algebraic (bounded)
quantization. In a nonzero unital normed algebra over the complex numbers,
in particular in every unital C*-algebra, no two elements satisfy the
canonical commutation relation  a b - b a = c 1  with c nonzero
(Wintner-Wielandt). So a quantization by a C*-algebra can only realise the
Poisson bracket relations asymptotically or through a deformed relation,
never by an exact Heisenberg pair. The smallest fuzzy sphere illustrates the
deformed relation: the Pauli matrices satisfy  X Y - Y X = 2 i Z  and the
quantized sphere equation  X^2 + Y^2 + Z^2 = 3.
Caveat: this is an obstruction and one example, not a characterization of
the C*-algebras arising from compact symplectic manifolds, which the post
asks about and which stays open here.
-/

namespace OMA.S_mo_230695

def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem main :
    ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A] (a b : A) (c : ℂ),
      c ≠ 0 →
      a * b - b * a ≠ c • (1 : A) ∧
      pauliX * pauliY - pauliY * pauliX = (2 * Complex.I) • pauliZ ∧
      pauliX * pauliX + pauliY * pauliY + pauliZ * pauliZ = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  sorry

end OMA.S_mo_230695
