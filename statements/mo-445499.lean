import Mathlib

/-!
# Unifying the Jordan-Chevalley, Iwasawa, Cartan, and Bruhat Decompositions on SL_2

Source: https://mathoverflow.net/q/445499
The question asks about unifying the four classical matrix/Lie group decompositions:
Jordan-Chevalley, Cartan, Iwasawa, and Bruhat decompositions.

This formalization states all four decompositions explicitly in rank 1 (gl_2 / sl_2 / SL_2):
1. Additive Jordan-Chevalley decomposition in M_2(k) over any algebraically closed field k:
   every matrix M ∈ M_2(k) splits uniquely as M = S + N where S is diagonalizable (conjugate
   in GL_2(k) to a diagonal matrix), N is nilpotent (N^2 = 0), and S * N = N * S.
2. Iwasawa decomposition SL_2(R) = SO(2) * A * N: every g ∈ SL_2(R) factors uniquely as
   k(θ) * a(r) * n(x) where k(θ) ∈ SO(2), a(r) = diag(r, r^(-1)) with r > 0, and
   n(x) = [[1, x], [0, 1]] with x ∈ R.
3. Cartan decomposition SL_2(R) = SO(2) * A_+ * SO(2): every g ∈ SL_2(R) factors as
   k_1 * diag(r, r^(-1)) * k_2 with k_1, k_2 ∈ SO(2) and r ≥ 1, and the singular-value
   parameter r ≥ 1 is uniquely determined by g (via Tr(g^T g) = r^2 + r^(-2)).
4. Bruhat decomposition SL_2(k) = B ⊔ B w B over any field k: every g ∈ SL_2(k) lies either
   in the upper-triangular Borel subgroup B or in the double coset B w B (where w = [[0,-1],[1,0]]),
   and not both.

Not formalized: Bruhat-Tits buildings or higher-rank reductive groups.

Credit: @yhay81
-/

namespace OMA.S_mo_445499

/-- Rotation matrix `[[c, -s], [s, c]]` in `SO(2)` (with `c^2 + s^2 = 1`). -/
def rotMat (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r t => match r, t with | 0, 0 => c | 0, 1 => -s | 1, 0 => s | 1, 1 => c

/-- Diagonal matrix `diag(r, r⁻¹)` over a field `k`. -/
def diagSL2 {k : Type} [Field k] (r : k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j => match i, j with | 0, 0 => r | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => r⁻¹

/-- Upper unipotent matrix `[[1, x], [0, 1]]` over a field `k`. -/
def unipSL2 {k : Type} [Field k] (x : k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j => match i, j with | 0, 0 => 1 | 0, 1 => x | 1, 0 => 0 | 1, 1 => 1

/-- Weyl element `[[0, -1], [1, 0]]` over a field `k`. -/
def weylSL2 (k : Type) [Field k] : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j => match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0

/-- A `2×2` matrix over `k` is diagonalizable if it is conjugate in `GL_2(k)` to a diagonal matrix. -/
def IsDiag2 {k : Type} [Field k] (S : Matrix (Fin 2) (Fin 2) k) : Prop :=
  ∃ (g : Matrix.GeneralLinearGroup (Fin 2) k) (d0 d1 : k),
    g.val * S * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val =
      Matrix.of fun i j => match i, j with | 0, 0 => d0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => d1

theorem main : (∀ (k : Type) [Field k] [IsAlgClosed k] (M : Matrix (Fin 2) (Fin 2) k), ∃! p : Matrix (Fin 2) (Fin 2) k × Matrix (Fin 2) (Fin 2) k, IsDiag2 p.1 ∧ p.2 * p.2 = 0 ∧ p.1 * p.2 = p.2 * p.1 ∧ M = p.1 + p.2) ∧ (∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∃! q : (ℝ × ℝ) × ℝ × ℝ, q.1.1 ^ 2 + q.1.2 ^ 2 = 1 ∧ 0 < q.2.1 ∧ g.val = rotMat q.1.1 q.1.2 * diagSL2 q.2.1 * unipSL2 q.2.2) ∧ (∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∃ r : ℝ, 1 ≤ r ∧ (∃ c1 s1 c2 s2 : ℝ, c1 ^ 2 + s1 ^ 2 = 1 ∧ c2 ^ 2 + s2 ^ 2 = 1 ∧ g.val = rotMat c1 s1 * diagSL2 r * rotMat c2 s2) ∧ ∀ r' : ℝ, 1 ≤ r' → (∃ c1 s1 c2 s2 : ℝ, c1 ^ 2 + s1 ^ 2 = 1 ∧ c2 ^ 2 + s2 ^ 2 = 1 ∧ g.val = rotMat c1 s1 * diagSL2 r' * rotMat c2 s2) → r' = r) ∧ (∀ (k : Type) [Field k] (g : Matrix.SpecialLinearGroup (Fin 2) k), (g.val 1 0 = 0 ∧ ¬ ∃ b1 b2 : Matrix.SpecialLinearGroup (Fin 2) k, b1.val 1 0 = 0 ∧ b2.val 1 0 = 0 ∧ g.val = b1.val * weylSL2 k * b2.val) ∨ (g.val 1 0 ≠ 0 ∧ ∃ b1 b2 : Matrix.SpecialLinearGroup (Fin 2) k, b1.val 1 0 = 0 ∧ b2.val 1 0 = 0 ∧ g.val = b1.val * weylSL2 k * b2.val)) := by sorry

end OMA.S_mo_445499
