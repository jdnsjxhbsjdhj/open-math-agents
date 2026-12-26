import Mathlib

/-!
Source: https://mathoverflow.net/questions/332837
Credit: @Kay0k1

Algebraic core of the second Chern class presentation via the dilogarithm
five-term relation and its group-averaging (elliptic/Tate-curve) deformation.

Over any field F and additive commutative group A:
1. Mobius (GL_2(F)) invariance of the cross-ratio cr(a, b, c, d).
2. Equivalence of the Bloch-Wigner five-term relation for D : F -> A
   (with inversion antisymmetry D(z^{-1}) = -D(z)) with the alternating
   5-point cross-ratio cocycle identity on (infty, 0, 1, x, y).
3. Elliptic/Tate-curve averaging stability: for any finite set S of GL_2(F)
   transformations (e.g. powers of q in the Tate curve F* / q^Z), summing a
   five-term cocycle over S preserves the five-point cocycle identity.
-/

namespace OMA.S_mo_332837

def cr {F : Type} [Field F] (a b c d : F) : F :=
  (a - c) * (b - d) / ((a - d) * (b - c))

def crInf {F : Type} [Field F] (b c d : F) : F :=
  (b - d) / (b - c)

def mob {F : Type} [Field F] (p q r s z : F) : F :=
  (p * z + q) / (r * z + s)

def FiveTerm {F A : Type} [Field F] [AddCommGroup A] (D : F → A) : Prop :=
  ∀ x y : F, x ≠ 0 → y ≠ 0 → x ≠ 1 → y ≠ 1 → x ≠ y →
    D x - D y + D (y / x) - D ((1 - x⁻¹) / (1 - y⁻¹)) + D ((1 - x) / (1 - y)) = 0

theorem main :
  (∀ (F : Type) [Field F] (p q r s a b c d : F),
    p * s - q * r ≠ 0 →
    r * a + s ≠ 0 → r * b + s ≠ 0 → r * c + s ≠ 0 → r * d + s ≠ 0 →
    a ≠ d → b ≠ c →
    cr (mob p q r s a) (mob p q r s b) (mob p q r s c) (mob p q r s d) = cr a b c d) ∧
  (∀ (F A : Type) [Field F] [AddCommGroup A] (D : F → A),
    (∀ z : F, z ≠ 0 → D z⁻¹ = -D z) →
    (FiveTerm D ↔
      ∀ x y : F, x ≠ 0 → y ≠ 0 → x ≠ 1 → y ≠ 1 → x ≠ y →
        D (crInf 0 1 x) - D (crInf 0 1 y) + D (crInf 0 x y) -
          D (crInf 1 x y) + D (cr 0 1 x y) = 0)) ∧
  (∀ (F A ι : Type) [Field F] [AddCommGroup A] (S : Finset ι)
     (f : ι → F → F) (D : F → A),
    (∀ g ∈ S, ∀ x y : F, x ≠ 0 → y ≠ 0 → x ≠ 1 → y ≠ 1 → x ≠ y →
      D (crInf (f g 0) (f g 1) (f g x)) - D (crInf (f g 0) (f g 1) (f g y)) +
        D (crInf (f g 0) (f g x) (f g y)) - D (crInf (f g 1) (f g x) (f g y)) +
        D (cr (f g 0) (f g 1) (f g x) (f g y)) = 0) →
    ∀ x y : F, x ≠ 0 → y ≠ 0 → x ≠ 1 → y ≠ 1 → x ≠ y →
      let cInf := fun b c d => ∑ g ∈ S, D (crInf (f g b) (f g c) (f g d))
      let c4 := fun a b c d => ∑ g ∈ S, D (cr (f g a) (f g b) (f g c) (f g d))
      cInf 0 1 x - cInf 0 1 y + cInf 0 x y - cInf 1 x y + c4 0 1 x y = 0) := by
  sorry

end OMA.S_mo_332837
