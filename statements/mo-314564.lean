import Mathlib

namespace OMA.S_mo_314564

/-!
# Lefschetz pencils, Euler characteristic, and symplectic Picard-Lefschetz Dehn twists

Source: https://mathoverflow.net/q/314564 (question body considers a right-veering freely periodic
diffeomorphism phi of a surface Sigma_{g,r}, its Stein-fillable open book M, and Lefschetz
pencils X -> D^2 with l Morse critical points and monodromy phi, corresponding to positive
factorizations in the mapping class group).

Formalized here are the exact topological and symplectic Picard-Lefschetz identities:
(1) exact Lefschetz fibration Euler-characteristic formula over D^2: with regular fiber
    Sigma_{g,r} (chi = 2 - 2g - r) and l Morse critical points (each attaching a 2-handle),
    chi(X) = 2 - 2g - r + l, and for a Stein-filling homology profile chi(X) = 1 - b_1 + b_2
    we have l = 2g + r - 1 - b_1 + b_2;
(2) exact Picard-Lefschetz Dehn-twist transvection T_v(x) = x + omega(x, v) * v for any
    alternating bilinear form omega (omega(v, v) = 0, omega(y, x) = -omega(x, y)):
    T_v preserves omega (omega(T_v x, T_v y) = omega(x, y)), fixes v (T_v v = v), and has
    explicit inverse T_v^{-1}(x) = x - omega(x, v) * v;
(3) exact SL(2, Z) torus Dehn-twist braid and boundary-twist identities for
    T_a = [[1, 1], [0, 1]] and T_b = [[1, 0], [-1, 1]]:
    det T_a = det T_b = 1, braid relation T_a * T_b * T_a = T_b * T_a * T_b,
    (T_a * T_b)^3 = -1, and (T_a * T_b)^6 = 1 (the order-6 Coxeter element in SL(2, Z) whose
    projective order is 3, with (T_a * T_b)^6 = 1 corresponding to the punctured-torus relation!).

Not formalized: existence of positive factorizations for all right-veering freely periodic
mapping classes or universal upper bounds on the number of critical points l.

Credit: @yhay81
-/

universe u v

def dehnT {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (ω : M →ₗ[R] M →ₗ[R] R) (v : M) (x : M) : M :=
  x + ω x v • v

def dehnTInv {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (ω : M →ₗ[R] M →ₗ[R] R) (v : M) (x : M) : M :=
  x - ω x v • v

def twistA : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![0, 1]]
def twistB : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![-1, 1]]

theorem main : (∀ (g r l b1 b2 : ℤ), (2 - 2 * g - r + l = 1 - b1 + b2 ↔ l = 2 * g + r - 1 - b1 + b2)) ∧ (∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] (ω : M →ₗ[R] M →ₗ[R] R) (v x y : M), (∀ u : M, ω u u = 0) → (∀ a b : M, ω b a = -ω a b) → (ω (dehnT ω v x) (dehnT ω v y) = ω x y ∧ dehnT ω v v = v ∧ dehnTInv ω v (dehnT ω v x) = x ∧ dehnT ω v (dehnTInv ω v x) = x)) ∧ (twistA.det = 1 ∧ twistB.det = 1 ∧ twistA * twistB * twistA = twistB * twistA * twistB ∧ (twistA * twistB) ^ 3 = -1 ∧ (twistA * twistB) ^ 6 = 1) := by sorry

end OMA.S_mo_314564
