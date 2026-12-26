import Mathlib

namespace OMA.S_mo_317088

/- The class group representation of an imaginary quadratic field in an explicit case.
The field Q(sqrt(-23)) has class number 3 and its Hilbert class field is the splitting field
of X^3 - X - 1 (classical facts, not formalised here). The statement concerns the Galois group
of that cubic over Q, acting on its three complex roots.
(1) The action on the roots is a bijection onto all permutations, so the group is S_3.
(2) For any ordering a, b, c of the complex roots, ((a-b)(b-c)(c-a))^2 = -23: the quadratic
    subfield is Q(sqrt(-23)) and the sign character `chi` is its quadratic character.
(3) There is a faithful representation rho into 2x2 matrices over F_3 which is upper
    triangular with diagonal characters (chi, 1), whose image is the whole group of such
    matrices, which has no invariant line complementary to the fixed one (the extension is
    not split), and whose trace is congruent modulo 3 to the character
    (number of fixed roots) - 1 of the irreducible two dimensional Artin representation
    of S_3, the one attached to the weight one cusp form of level 23. -/

open Polynomial

/-- The cubic of discriminant -23. -/
noncomputable def cubic : ℚ[X] := X ^ 3 - X - 1

instance : Fact ((cubic.map (algebraMap ℚ ℂ)).Splits) := Polynomial.Gal.splits_ℚ_ℂ

/-- The action of the Galois group of the cubic on its three complex roots. -/
noncomputable def act : cubic.Gal →* Equiv.Perm (cubic.rootSet ℂ) :=
  Polynomial.Gal.galActionHom cubic ℂ

/-- The sign character of the Galois group, with values in F_3. -/
noncomputable def chi (σ : cubic.Gal) : ZMod 3 :=
  ((Equiv.Perm.sign (act σ) : ℤˣ) : ℤ)

/-- The upper triangular matrix with diagonal (e, 1) and upper right entry b. -/
def tri (e b : ZMod 3) : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![e, b; 0, 1]

theorem main :
    Function.Bijective act ∧
    (∀ a b c : ℂ, cubic.map (algebraMap ℚ ℂ) = (X - C a) * (X - C b) * (X - C c) →
      ((a - b) * (b - c) * (c - a)) ^ 2 = -23) ∧
    ∃ ρ : cubic.Gal →* Matrix (Fin 2) (Fin 2) (ZMod 3),
      Function.Injective ρ ∧
      (∀ σ, ∃ b : ZMod 3, ρ σ = tri (chi σ) b) ∧
      (∀ e b : ZMod 3, e = 1 ∨ e = -1 → ∃ σ, ρ σ = tri e b) ∧
      (¬ ∃ w : Fin 2 → ZMod 3, w 1 ≠ 0 ∧ ∀ σ, ∃ c : ZMod 3, (ρ σ).mulVec w = c • w) ∧
      (∀ σ, Matrix.trace (ρ σ) =
        ((Function.fixedPoints ⇑(act σ)).ncard : ZMod 3) - 1) := by
  sorry

end OMA.S_mo_317088
