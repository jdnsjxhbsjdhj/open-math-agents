import Mathlib

/- Fundamental SL_2 trace identities for the Fuchsian monodromy problem on the punctured torus
and the 4-punctured sphere.
For any commutative ring R and matrices A, B, C, D in SL_2(R):
(1) the fundamental trace identity: tr(A * B) + tr(A * B^-1) = tr(A) * tr(B);
(2) Fricke's punctured-torus commutator trace identity:
    tr(A * B * A^-1 * B^-1) = tr(A)^2 + tr(B)^2 + tr(A * B)^2 - tr(A) * tr(B) * tr(A * B) - 2;
(3) the Jimbo-Fricke-Klein cubic relation for the 4-punctured sphere monodromy A * B * C * D = 1:
    setting x = tr(AB), y = tr(BC), z = tr(CA) and a = tr(A), b = tr(B), c = tr(C), d = tr(D),
    x^2 + y^2 + z^2 + x*y*z - (a*b + c*d)*x - (b*c + a*d)*y - (c*a + b*d)*z
      + a^2 + b^2 + c^2 + d^2 + a*b*c*d - 4 = 0.
The referenced paper equations 6.1-6.5 are omitted from the post, so exact fit to the paper cannot
be verified; these identities form the standard algebraic core of SL_2 Fuchsian monodromy. -/
namespace OMA.S_mo_146099

/-- The trace of an element of SL_2(R). -/
def slTrace {R : Type*} [CommRing R] (M : Matrix.SpecialLinearGroup (Fin 2) R) : R :=
  Matrix.trace (M : Matrix (Fin 2) (Fin 2) R)

theorem main :
    (∀ (R : Type*) [CommRing R] (A B : Matrix.SpecialLinearGroup (Fin 2) R),
      slTrace (A * B) + slTrace (A * B⁻¹) = slTrace A * slTrace B) ∧
    (∀ (R : Type*) [CommRing R] (A B : Matrix.SpecialLinearGroup (Fin 2) R),
      slTrace (A * B * A⁻¹ * B⁻¹) =
        slTrace A ^ 2 + slTrace B ^ 2 + slTrace (A * B) ^ 2 -
          slTrace A * slTrace B * slTrace (A * B) - 2) ∧
    (∀ (R : Type*) [CommRing R] (A B C D : Matrix.SpecialLinearGroup (Fin 2) R),
      A * B * C * D = 1 →
      let a := slTrace A
      let b := slTrace B
      let c := slTrace C
      let d := slTrace D
      let x := slTrace (A * B)
      let y := slTrace (B * C)
      let z := slTrace (C * A)
      x ^ 2 + y ^ 2 + z ^ 2 + x * y * z -
        (a * b + c * d) * x - (b * c + a * d) * y - (c * a + b * d) * z +
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + a * b * c * d - 4 = 0) := by
  sorry

end OMA.S_mo_146099
