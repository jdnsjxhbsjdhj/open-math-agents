import Mathlib

/- Why the type A even twisted family is special. On gl_N take the pinned diagram involution s(X) = -J X^T J^(-1), J the alternating antidiagonal matrix. It is an involutive Lie algebra automorphism. A root vector fixed by the diagram flip is multiplied by (-1)^N, so for N = 2n+1 it lies in the odd part. A root composes with its flipped image (so that twice a restricted root is again a root, type BC) exactly when N is odd. Linear algebraic source of the anomaly only, no affine Schubert geometry. -/
namespace OMA.S_mo_365261

open Matrix

def Jalt (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i j => if j = i.rev then (-1) ^ (i : ℕ) else 0

def s {N : ℕ} (X : Matrix (Fin N) (Fin N) ℚ) : Matrix (Fin N) (Fin N) ℚ :=
  -(Jalt N * X.transpose * (Jalt N).transpose)

theorem main : ∀ N : ℕ, 2 ≤ N →
    (∀ X Y : Matrix (Fin N) (Fin N) ℚ, s (X * Y - Y * X) = s X * s Y - s Y * s X) ∧
    (∀ X : Matrix (Fin N) (Fin N) ℚ, s (s X) = X) ∧
    (∀ i : Fin N, i ≠ i.rev → s (Matrix.single i i.rev (1 : ℚ)) = (-1 : ℚ) ^ N • Matrix.single i i.rev 1) ∧
    ((∃ i j : Fin N, i ≠ j ∧ j = j.rev ∧ i ≠ i.rev) ↔ Odd N) ∧
    (∀ i m : Fin N, m = m.rev → i ≠ m →
      Matrix.single i m (1 : ℚ) * s (Matrix.single i m 1) - s (Matrix.single i m 1) * Matrix.single i m 1 ≠ 0) := by
  sorry

end OMA.S_mo_365261
