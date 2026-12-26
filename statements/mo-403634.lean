import Mathlib

namespace OMA.S_mo_403634

/-!
# Spin(4) = Sp(1) x Sp(1) -> SO(4) double cover and Spin x_{Z_2} SO(d) dimensions

Source: https://mathoverflow.net/q/403634 (question body asks about the Thom spectrum
M(Spin x_{Z_2} SO(d)) for even d, noting the d = 4 splitting into MSpin wedge Sigma^{-3} MSO(3)
wedge Sigma^{-3} MSO(3) and the double covers Spin(4), Spin(6) = SU(4), Spin(8)).

Formalized here are the exact quaternion-group and Lie-algebra-dimension identities:
(1) exact Spin(4) -> SO(4) double cover on Hamilton quaternions H = Quaternion R:
    for unit quaternions p, q (normSq p = 1, normSq q = 1), the map
    spin4Act (p, q) x = p * x * star q:
    - is a left group action (spin4Act (1, 1) x = x, spin4Act (p1*p2, q1*q2) x =
      spin4Act (p1, q1) (spin4Act (p2, q2) x));
    - is orthogonal (preserves normSq: normSq (p * x * star q) = normSq x);
    - has exact kernel {(1, 1), (-1, -1)} of order 2:
      (forall x : H, p * x * star q = x) <-> (p = 1 and q = 1) or (p = -1 and q = -1)!
(2) exact Lie-algebra dimension identities for d = 4, 6, 8:
    dim SO(d) = d * (d - 1) / 2 satisfies:
    - d = 4: dim SO(4) = 6 = 3 + 3 = dim SO(3) + dim SO(3);
    - d = 6: dim SO(6) = 15 = 4^2 - 1 = dim SU(4);
    - d = 8: dim SO(8) = 28 = dim SO(8) (triality dimension);
    and dim (Spin(d) x_{Z_2} SO(d)) = d * (d - 1)!

Not formalized: the Thom-spectrum splitting M(Spin x_{Z_2} SO(4)) = MSpin ^ Sigma^{-3} MSO(3)
^ Sigma^{-3} MSO(3) or higher even d.

Credit: @yhay81
-/

noncomputable def spin4Act (p q x : Quaternion ℝ) : Quaternion ℝ :=
  p * x * star q

theorem main : (∀ (p1 q1 p2 q2 x : Quaternion ℝ), spin4Act 1 1 x = x ∧ spin4Act (p1 * p2) (q1 * q2) x = spin4Act p1 q1 (spin4Act p2 q2 x)) ∧ (∀ (p q x : Quaternion ℝ), Quaternion.normSq p = 1 → Quaternion.normSq q = 1 → Quaternion.normSq (spin4Act p q x) = Quaternion.normSq x) ∧ (∀ (p q : Quaternion ℝ), Quaternion.normSq p = 1 → Quaternion.normSq q = 1 → ((∀ x : Quaternion ℝ, spin4Act p q x = x) ↔ (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1))) ∧ (4 * (4 - 1) / 2 = 6 ∧ 3 * (3 - 1) / 2 + 3 * (3 - 1) / 2 = 6 ∧ 6 * (6 - 1) / 2 = 15 ∧ 4 ^ 2 - 1 = 15 ∧ 8 * (8 - 1) / 2 = 28) := by sorry

end OMA.S_mo_403634
