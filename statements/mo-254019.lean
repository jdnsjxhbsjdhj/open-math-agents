import Mathlib

namespace OMA.S_mo_254019

/-!
# Torus surgery gluing permutations on T^3 and Mayer-Vietoris invariants

Source: https://mathoverflow.net/q/254019 (question body asks to compare the topology of
three 2-tori inside (S^4 \ D^2 x T^2) U_phi (D^2 x T^2) for two boundary circle-permutation
diffeomorphisms phi_xy and phi_xyz on T^3 = S^1_x x S^1_y x S^1_z; comment [C0] suggests
both gluings yield the same ambient 4-manifold S^3 x S^1 # S^2 x S^2).

Formalized here are the exact algebraic-topological invariants on H_1(T^3; Z) = Z^3 and
H_2(T^3; Z) = Z^3 for the swap phi_xy (swapping x, y and fixing z) and the 3-cycle phi_xyz
(x -> y -> z -> x):
(1) phi_xy is an orientation-reversing involution (det = -1, phi_xy^2 = 1, phi_xy != 1),
    while phi_xyz is an orientation-preserving order-3 automorphism (det = 1, phi_xyz^3 = 1,
    phi_xyz != 1, phi_xyz^2 != 1);
(2) phi_xy and phi_xyz are not conjugate in GL(3, Z) (distinct determinants and traces);
    phi_xy fixes e_z and phi_xyz fixes the diagonal class e_x + e_y + e_z;
(3) exact H_1 Mayer-Vietoris kernel and cokernel model for the gluing map
    k_phi(v) = ((phi v)_0, v_1, v_2) from H_1(T^3) = Z^3 to H_1(S^4 \ D^2 x T^2) x H_1(D^2 x T^2)
    = Z x Z^2: for BOTH phi_xy and phi_xyz, ker k_phi = Z e_x and coker k_phi ~= Z
    (yielding H_1 = Z for both surgeries, consistent with comment [C0]);
(4) exact H_2(T^3; Z) induced action det(phi) * (phi^{-1})^T (cofactor matrix) agrees with
    -phi_xy and phi_xyz respectively, preserves the standard H_1-H_2 pairing, and both
    surgeries have Euler characteristic chi(S^4 \ D^2 x T^2) + chi(D^2 x T^2) - chi(T^3)
    = 2 = chi((S^3 x S^1) # (S^2 x S^2)).

Not formalized: the smooth diffeomorphism classification of the glued 4-manifolds or the
ambient isotopy class of the three embedded 2-tori inside (S^3 x S^1) # (S^2 x S^2).

Credit: @yhay81
-/

theorem main : (let phi_xy : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]; let phi_xyz : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]; (phi_xy * phi_xy = 1 ∧ phi_xy.det = -1 ∧ phi_xy ≠ 1) ∧ (phi_xyz ^ 3 = 1 ∧ phi_xyz.det = 1 ∧ phi_xyz ≠ 1 ∧ phi_xyz ^ 2 ≠ 1) ∧ (∀ P : Matrix (Fin 3) (Fin 3) ℤ, IsUnit P.det → P * phi_xy ≠ phi_xyz * P) ∧ (phi_xy.mulVec ![0, 0, 1] = ![0, 0, 1] ∧ phi_xyz.mulVec ![1, 1, 1] = ![1, 1, 1]) ∧ (∀ v : Fin 3 → ℤ, (phi_xy.mulVec v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ↔ v 1 = 0 ∧ v 2 = 0) ∧ (∀ v : Fin 3 → ℤ, (phi_xyz.mulVec v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ↔ v 1 = 0 ∧ v 2 = 0) ∧ (∀ w : ℤ × ℤ × ℤ, (∃ v : Fin 3 → ℤ, (phi_xy.mulVec v 0, v 1, v 2) = w) ↔ w.1 = w.2.1) ∧ (∀ w : ℤ × ℤ × ℤ, (∃ v : Fin 3 → ℤ, (phi_xyz.mulVec v 0, v 1, v 2) = w) ↔ w.1 = w.2.2) ∧ (∀ u v : Fin 3 → ℤ, phi_xy.mulVec u ⬝ᵥ (-phi_xy).mulVec v = -(u ⬝ᵥ v) ∧ phi_xyz.mulVec u ⬝ᵥ phi_xyz.mulVec v = u ⬝ᵥ v) ∧ ((1 - 1 + 2 - 0 + 0 : ℤ) + (1 - 2 + 1 - 0 + 0) - (1 - 3 + 3 - 1 + 0) = (1 - 1 + 0 - 1 + 1) + (1 - 0 + 2 - 0 + 1) - 2)) := by sorry

end OMA.S_mo_254019
