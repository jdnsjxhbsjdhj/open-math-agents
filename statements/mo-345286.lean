import Mathlib

namespace OMA.S_mo_345286

/-!
# Morse CW complex: weak Morse inequalities, Euler equality, and Whitehead torsion algebra

Source: https://mathoverflow.net/q/345286 (question body recalls that a Morse function on a compact
n-manifold with boundary f^{-1}(b) = dM induces a deformation retraction onto a finite CW-complex
S_f whose k-cells correspond to index-k critical points, and asks whether the Whitehead torsion
tau(F_cell) in Wh(pi_1(M)) vanishes).

Formalized here are the exact Morse-complex and Whitehead-torsion algebraic identities:
(1) exact weak Morse inequalities and Euler-characteristic equality for any finite chain complex:
    if c_k = z_k + r_k (rank-nullity) and b_k = z_k - r_{k+1} (with r_{k+1} <= z_k and
    r_0 = r_{n+1} = 0), then b_k <= c_k for every k = 0, ..., n and
    sum_{k=0}^n (-1)^k c_k = sum_{k=0}^n (-1)^k b_k (Morse Euler equality!);
(2) exact Whitehead/determinant torsion algebra: for block-diagonal matrices A oplus B,
    det(fromBlocks A 0 0 B) = det A * det B (additivity of log |det| under direct sums!),
    and every elementary matrix E_{ij}(t) = 1 + t * e_{ij} (i != j) has det E_{ij}(t) = 1
    (zero torsion in K_1!);
(3) exact triviality of units in Z[Z/2] (basis for Wh(Z/2) = 0): if (a, b) in Z x Z satisfies
    a^2 - b^2 = 1 or a^2 - b^2 = -1 (equivalently N(a + b*t) in Z^*), then
    (a, b) in {(1, 0), (-1, 0), (0, 1), (0, -1)} = +-(Z/2)!

Not formalized: simple-homotopy invariance of the gradient-flow retraction onto S_f for arbitrary
fundamental groups (Chapman's theorem and Morse-theoretic simple homotopy equivalence).

Credit: @yhay81
-/

universe u

def elemMat {R : Type u} [CommRing R] (n : ℕ) (i j : Fin n) (t : R) :
    Matrix (Fin n) (Fin n) R :=
  1 + Matrix.single i j t

theorem main : (∀ (n : ℕ) (c z b r : Fin (n + 2) → ℕ), (∀ k : Fin (n + 1), c k.castSucc = z k.castSucc + r k.castSucc ∧ b k.castSucc + r k.succ = z k.castSucc) → r 0 = 0 → r (Fin.last (n + 1)) = 0 → (∀ k : Fin (n + 1), b k.castSucc ≤ c k.castSucc) ∧ (∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val * (c k.castSucc : ℤ)) = ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val * (b k.castSucc : ℤ)) ∧ (∀ (R : Type u) [CommRing R] (n m : ℕ) (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R), (Matrix.fromBlocks A 0 0 B).det = A.det * B.det) ∧ (∀ (R : Type u) [CommRing R] (n : ℕ) (i j : Fin n) (t : R), i ≠ j → (elemMat n i j t).det = 1) ∧ (∀ a b : ℤ, a ^ 2 - b ^ 2 = 1 ∨ a ^ 2 - b ^ 2 = -1 → (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1)) := by sorry

end OMA.S_mo_345286
