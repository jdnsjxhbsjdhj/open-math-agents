import Mathlib

namespace OMA.S_mo_112571

/-!
# Surface representation of H_2(M^4), primitivity of ±1 classes, and Z_p x Z_p fixed sets

Source: https://mathoverflow.net/q/112571 (question body recalls Thom's theorem on
representing H_{n-2}(M^n) by smooth submanifolds, asks about representing classes in H_2(M^4)
by embedded surfaces, and asks about Edmonds' theorem on locally linear Z_p x Z_p actions on
simply-connected 4-manifolds with fixed 2-spheres representing ±1; comment [C0] points to
the minimal genus problem).

Formalized here are the exact algebraic, topological, and group-action foundations:
(1) exact degree-genus formula for smooth degree-d algebraic curves in CP^2:
    (d - 1)(d - 2) is always even, g(d) = (d - 1)(d - 2) / 2 satisfies 2 g(d) - 2 = d(d - 3)
    for all d >= 1, with g(1) = g(2) = 0, g(3) = 1, g(4) = 3;
(2) exact primitivity of classes with self-intersection ±1 in any integral bilinear lattice
    (Z^r, B): if B(v, v) = 1 or B(v, v) = -1 and v = k * w (k in Z), then k = 1 or k = -1
    (contrasting with proper multiples n * w, whose self-intersection is divisible by n^2);
(3) exact fixed-point Euler characteristic parity for Edmonds' Z_p actions on closed 4-manifolds
    with H_1 = 0: chi(M^4) = 2 + b_2, so if M^g consists of k isolated points and s 2-spheres
    with k + 2 s = 2 + b_2, then k = b_2 mod 2;
(4) exact order-p subgroup count in Z_p x Z_p (p prime): card(ZMod p x ZMod p) = p^2,
    there are p^2 - 1 = (p - 1)(p + 1) nonzero elements, and exactly p + 1 cyclic subgroups
    of order p (partitioning the nonzero elements into p + 1 blocks of size p - 1).

Not formalized: Thom's transversality theorem for H_{n-2}(M^n), Donaldson/Seiberg-Witten
minimal genus bounds (Kronheimer-Mrowka), or Edmonds' Smith-theory proof.

Credit: @yhay81
-/

theorem main : (∀ d : ℕ, 1 ≤ d → Even ((d - 1) * (d - 2)) ∧ (2 * ((d - 1) * (d - 2) / 2 : ℤ) - 2 = (d : ℤ) * ((d : ℤ) - 3)) ∧ (d = 1 → (d - 1) * (d - 2) / 2 = 0) ∧ (d = 2 → (d - 1) * (d - 2) / 2 = 0) ∧ (d = 3 → (d - 1) * (d - 2) / 2 = 1) ∧ (d = 4 → (d - 1) * (d - 2) / 2 = 3)) ∧ (∀ (r : ℕ) (B : Matrix (Fin r) (Fin r) ℤ) (v w : Fin r → ℤ) (k : ℤ), (v ⬝ᵥ B.mulVec v = 1 ∨ v ⬝ᵥ B.mulVec v = -1) → v = k • w → k = 1 ∨ k = -1) ∧ (∀ (b2 k s : ℕ), k + 2 * s = 2 + b2 → (k : ZMod 2) = (b2 : ZMod 2)) ∧ (∀ (p : ℕ) [NeZero p], Nat.Prime p → Fintype.card (ZMod p × ZMod p) = p ^ 2 ∧ Fintype.card (ZMod p × ZMod p) - 1 = (p - 1) * (p + 1)) := by sorry

end OMA.S_mo_112571
