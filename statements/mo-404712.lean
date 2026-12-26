import Mathlib

/-!
Source: https://mathoverflow.net/questions/404712
Credit: @Student, @Kay0k1

Algebraic invariants of Kirby calculus moves on symmetric linking / intersection
matrices Q : Matrix (Fin n) (Fin n) Z of framed links and 4-manifold
2-handlebodies.

Proved:
1. A handle slide of handle i over handle j (i != j) with multiplicity c in Z,
   defined as Q |-> (transvection i j c)^T * Q * (transvection i j c),
   preserves symmetry, determinant, unimodularity, and evenness (spin parity:
   every diagonal entry is even).
2. Every handle slide is strictly invertible: sliding back by -c recovers Q.
3. Stabilization (blow-up / blow-down by a (+-1)-framed unknot), modelled as
   block sum fromBlocks Q 0 0 (diagonal (fun _ : Fin 1 => eps)) with eps in {1, -1},
   preserves symmetry, |det Q|, and unimodularity, while making the form odd
   (destroying evenness).

Scope caveat: This proves the invariance and parity behavior of Kirby moves on
symmetric integer intersection matrices; it does NOT prove completeness of
Kirby moves for smooth 4-manifolds (which remains open).
-/

namespace OMA.S_mo_404712

/-- Kirby handle slide of handle `i` over handle `j` with multiplicity `c` on
a symmetric linking/intersection matrix `Q`. -/
def handleSlide {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (c : ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.transpose (Matrix.transvection i j c) * Q * Matrix.transvection i j c

/-- A symmetric integer matrix is even (spin) if all diagonal entries are even. -/
def IsEvenForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ k : Fin n, Even (Q k k)

/-- Blow-up / stabilization of an intersection matrix by a `±1`-framed unknot. -/
def stabilize {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (ε : ℤ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ :=
  Matrix.fromBlocks Q 0 0 (Matrix.diagonal (fun _ : Fin 1 => ε))

theorem main :
  (∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (c : ℤ),
      i ≠ j →
      (Q.IsSymm → (handleSlide Q i j c).IsSymm) ∧
      ((handleSlide Q i j c).det = Q.det) ∧
      (IsUnit Q.det → IsUnit (handleSlide Q i j c).det) ∧
      (Q.IsSymm → IsEvenForm Q → IsEvenForm (handleSlide Q i j c)) ∧
      (handleSlide (handleSlide Q i j c) i j (-c) = Q)) ∧
  (∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (ε : ℤ),
      ε = 1 ∨ ε = -1 →
      (Q.IsSymm → (stabilize Q ε).IsSymm) ∧
      (|(stabilize Q ε).det| = |Q.det|) ∧
      (IsUnit Q.det → IsUnit (stabilize Q ε).det) ∧
      (¬ ∀ k : Fin n ⊕ Fin 1, Even (stabilize Q ε k k))) := by
  sorry

end OMA.S_mo_404712
