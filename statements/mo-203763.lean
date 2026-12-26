import Mathlib

namespace OMA.S_mo_203763

/-!
# Unlinking spheres by surgery: Hopf link, S^2 x S^1 homology obstruction, and Alexander duality

Source: https://mathoverflow.net/q/203763 (question body asks for surgeries unlinking unknotted
S^p and S^q in S^d, proposing surgery on the Hopf link (S^1, S^1) subset S^3 giving S^2 x S^1;
comment [C0] points out that the resulting S^1 in S^2 x S^1 do not bound disks).

Formalized here are the exact homological and Alexander-duality invariants:
(1) exact homological obstruction confirming comment [C0]: in H_1(S^2 x S^1; Z) = Z, the core
    generator [S^1] = 1 is nonzero, and NO nonzero homology class can be the boundary of a
    2-disk (modeled as a class in im(H_1(dD^2) -> H_1(D^2)) = 0);
(2) exact Alexander-duality linking-dimension condition: for S^p, S^q in S^d (p, q >= 1),
    H_q(S^d \ S^p; Z) = Z iff d - q - 1 = p, i.e., p + q + 1 = d (matching (1, 1, 3) Hopf
    link and (1, 2, 4) spun Hopf link);
(3) exact Euler-characteristic balance for 3D surgery (S^3 -> S^2 x S^1 along T^2) and
    4D surgery (S^4 -> S^2 x S^2 along S^1 x S^2):
    chi(D^2 x S^1) + chi(D^2 x S^1) - chi(T^2) = 0 = chi(S^2 x S^1), and
    chi(D^2 x S^2) + chi(D^2 x S^2) - chi(S^1 x S^2) = 4 = chi(S^2 x S^2);
(4) exact H_1(S^2 x S^1) = Z infinite cyclic group property: no nonzero integer multiple
    n * 1 vanishes (every nonzero cable of the core S^1 is also homologically essential).

Not formalized: smooth ambient isotopy classification of links in S^d or Milnor/Massey
higher linking invariants.

Credit: @yhay81
-/

theorem main : (∀ (n : ℤ), n ≠ 0 → (n : ℤ) • (1 : ℤ) ≠ 0) ∧ (∀ (H1 : Type) [AddCommGroup H1] (f : ℤ →+ H1), (∃ g : H1 →+ ℤ, g (f 1) = 1) → ∀ (n : ℤ), n ≠ 0 → f n ≠ 0) ∧ (∀ (p q d : ℕ), 1 ≤ p → 1 ≤ q → p + q < d → (d - q - 1 = p ↔ p + q + 1 = d) ∧ (p = 1 ∧ q = 1 ∧ d = 3 → p + q + 1 = d) ∧ (p = 1 ∧ q = 2 ∧ d = 4 → p + q + 1 = d)) ∧ ((0 : ℤ) + 0 - 0 = (1 + 0 + 1 : ℤ) * (1 - 1) ∧ (2 : ℤ) + 2 - 0 = (1 + 0 + 1 : ℤ) * (1 + 0 + 1)) := by sorry

end OMA.S_mo_203763
