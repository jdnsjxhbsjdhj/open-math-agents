import Mathlib

/-!
# The algebraic Gauss-Manin connection of the Legendre family

Source: https://mathoverflow.net/questions/158498

The post compares the Gauss-Manin connection on relative de Rham cohomology, defined
algebro-geometrically (the differential of the E_1 term of the spectral sequence of the
filtered de Rham complex, the Katz-Oda construction), with Getzler's connection on periodic cyclic
homology, and asks what the de Rham side looks like and how to match it. This file computes the
de Rham side completely for the basic example, the Legendre family y^2 = x (x - 1) (x - l) of
elliptic curves over the l line.

K is a field of characteristic zero containing x, l, y with y^2 = x (x - 1) (x - l) (for instance
the function field Q(l)(x, y) of the family). Dx is the vertical derivation d/dx, and Dl is the
lift of d/dl with Dl x = 0, which is the Katz-Oda recipe: a relative 1-form is g dx, the
Gauss-Manin derivative of its class is the class of (Dl g) dx, and exact relative forms are the
(Dx h) dx. With omega = dx / y and eta = x dx / y, the theorem main states, as identities in K
that give equalities of classes in H^1_dR modulo exact forms:
1. the Picard-Fuchs equation l (1 - l) omega'' + (1 - 2 l) omega' - omega / 4 = d(y / (2 (x - l)^2));
2. the Gauss-Manin connection in the basis (omega, eta):
   nabla omega = omega / (2 (1 - l)) - eta / (2 l (1 - l)) + d(y / (l (1 - l) (x - l))),
   nabla eta = omega / (2 (1 - l)) - eta / (2 (1 - l)) + d(y / ((1 - l) (x - l))).
-/

namespace OMA.S_mo_158498

theorem main : ∀ (K : Type) [Field K] [CharZero K] (Dx Dl : Derivation ℤ K K) (x l y : K),
    Dx x = 1 → Dx l = 0 → Dl x = 0 → Dl l = 1 →
    y ≠ 0 → x - l ≠ 0 → l ≠ 0 → 1 - l ≠ 0 →
    y ^ 2 = x * (x - 1) * (x - l) →
    (l * (1 - l) * Dl (Dl y⁻¹) + (1 - 2 * l) * Dl y⁻¹ - y⁻¹ / 4 =
      Dx (y / (2 * (x - l) ^ 2))) ∧
    (Dl y⁻¹ = y⁻¹ / (2 * (1 - l)) - x * y⁻¹ / (2 * l * (1 - l)) +
      Dx (y / (l * (1 - l) * (x - l)))) ∧
    (Dl (x * y⁻¹) = y⁻¹ / (2 * (1 - l)) - x * y⁻¹ / (2 * (1 - l)) +
      Dx (y / ((1 - l) * (x - l)))) := by
  sorry

end OMA.S_mo_158498
