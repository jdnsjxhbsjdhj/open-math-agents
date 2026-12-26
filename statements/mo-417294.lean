import Mathlib

/-!
# Non-commutative knot invariants

Source: https://mathoverflow.net/questions/417294

We formalize the algebraic foundations and explicit knot computations of non-commutative and
classical Alexander invariants (Fox free differential calculus, Cochran–Harvey higher-order
commutator derivatives, Wada's twisted Alexander polynomial, and Seifert matrix Alexander
polynomials):
1. **Non-commutative Fox Free Differential Calculus**:
   For any (possibly non-commutative) ring `R` and generator homomorphism `α : Fin n → Rˣ`,
   we define word evaluation `evalWord α w : Rˣ` and the non-commutative Fox derivatives
   `foxDeriv α j w : R`, proving the product rule, inverse rule, free-cancellation invariance,
   the **Fundamental Formula of Fox Calculus**
     `∑ j : Fin n, foxDeriv α j w * ((α j : R) - 1) = (evalWord α w : R) - 1`,
   and the **Non-commutative Commutator Fox Formula**
     `foxDeriv α j [u, v] = (1 - φ(u v u⁻¹)) * ∂u/∂x_j + (φ(u) - φ([u, v])) * ∂v/∂x_j`.
2. **Non-commutative & Twisted Alexander Invariant of the Trefoil Knot `3₁`**:
   - For any ring `R` and units `A, B : Rˣ` satisfying the trefoil Wirtinger relation
     `A * B * A = B * A * B`, the Fox derivatives of the trefoil relator `x y x y⁻¹ x⁻¹ y⁻¹`
     equal `1 - B + A * B` and `-1 + A - B * A`, satisfying the Fox relation.
   - For the explicit non-abelian parabolic `SL₂(ℤ)` representation
     `A = !![1, 1; 0, 1]`, `B = !![1, 0; -1, 1]`, we prove `A * B * A = B * A * B`,
     `A * B ≠ B * A`, and the exact **Wada twisted Alexander determinant factorization**
     `det(1 - t • B + t² • (A * B)) = (1 - t)² * (1 + t²) = det(t • B - 1) * (1 + t²)`
     in `Matrix (Fin 2) (Fin 2) R` over every commutative ring `R`, yielding the twisted
     Alexander polynomial `1 + t²` (versus the classical `1 - t + t²`).
3. **Seifert Matrix Alexander Polynomials**:
   For any `2g × 2g` integer Seifert matrix `V` with `det(V - Vᵀ) = 1`, we prove normalization
   `Δ_V(1) = 1`, palindromic Laurent symmetry `u^(2g) * Δ_V(u⁻¹) = Δ_V(u)` for every unit `u`
   in any commutative ring `R`, and explicit Seifert computations for the trefoil `3₁`
   (`t² - t + 1`) and figure-eight `4₁` (`-t² + 3 t - 1`).
-/

namespace OMA.S_mo_417294

/-- A word in the free group on `n` generators `x_0, …, x_{n-1}`: `(i, true)` represents `x_i`
and `(i, false)` represents `x_i⁻¹`. -/
abbrev FreeWord (n : ℕ) : Type := List (Fin n × Bool)

/-- Formal inverse of a free word. -/
def invWord {n : ℕ} (w : FreeWord n) : FreeWord n :=
  (w.reverse).map (fun p => (p.1, !p.2))

/-- Commutator `[u, v] = u v u⁻¹ v⁻¹` of two free words. -/
def commWord {n : ℕ} (u v : FreeWord n) : FreeWord n :=
  u ++ v ++ invWord u ++ invWord v

/-- Evaluation homomorphism `F_n → Rˣ` determined by `α : Fin n → Rˣ` in a (possibly
non-commutative) ring `R`. -/
def evalWord {R : Type} [Ring R] {n : ℕ} (α : Fin n → Rˣ) : FreeWord n → Rˣ
  | [] => 1
  | (i, true) :: w => α i * evalWord α w
  | (i, false) :: w => (α i)⁻¹ * evalWord α w

/-- The `j`-th non-commutative Fox free derivative `∂w / ∂x_j ∈ R` evaluated under `α : Fin n → Rˣ`. -/
def foxDeriv {R : Type} [Ring R] {n : ℕ} (α : Fin n → Rˣ) (j : Fin n) : FreeWord n → R
  | [] => 0
  | (i, true) :: w => (if i = j then 1 else 0) + (α i : R) * foxDeriv α j w
  | (i, false) :: w =>
      (if i = j then -(((α i)⁻¹ : Rˣ) : R) else 0) + (((α i)⁻¹ : Rˣ) : R) * foxDeriv α j w

/-- The Wirtinger relator `x y x y⁻¹ x⁻¹ y⁻¹` of the trefoil knot `3₁`. -/
def trefoilRelator : FreeWord 2 :=
  [(0, true), (1, true), (0, true), (1, false), (0, false), (1, false)]

/-- First generator `A = !![1, 1; 0, 1]` of the parabolic `SL₂(ℤ)` representation of `π₁(S³ \ 3₁)`. -/
def trefoilMatA : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

/-- Second generator `B = !![1, 0; -1, 1]` of the parabolic `SL₂(ℤ)` representation of `π₁(S³ \ 3₁)`. -/
def trefoilMatB : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 1]

/-- Seifert Alexander determinant `Δ_V(t) = det(t • V - Vᵀ)` evaluated at `t : R` for a square
integer Seifert matrix `V`. -/
def seifertAlexander {m : ℕ} (V : Matrix (Fin m) (Fin m) ℤ) {R : Type} [CommRing R] (t : R) : R :=
  Matrix.det (t • V.map (Int.castRingHom R) - V.transpose.map (Int.castRingHom R))

/-- Standard `2 × 2` Seifert matrix of the trefoil knot `3₁`. -/
def trefoilSeifert : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, -1]

/-- Standard `2 × 2` Seifert matrix of the figure-eight knot `4₁`. -/
def figureEightSeifert : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, -1]

theorem main :
    -- Part 1: Non-commutative Fox free differential calculus
    (∀ (R : Type) [Ring R] (n : ℕ) (α : Fin n → Rˣ),
      (∀ (j : Fin n) (u v : FreeWord n),
        foxDeriv α j (u ++ v) = foxDeriv α j u + (evalWord α u : R) * foxDeriv α j v) ∧
      (∀ (j : Fin n) (w : FreeWord n),
        foxDeriv α j (invWord w) = -(((evalWord α w)⁻¹ : Rˣ) : R) * foxDeriv α j w) ∧
      (∀ (j i : Fin n) (u v : FreeWord n),
        foxDeriv α j (u ++ [(i, true), (i, false)] ++ v) = foxDeriv α j (u ++ v) ∧
        foxDeriv α j (u ++ [(i, false), (i, true)] ++ v) = foxDeriv α j (u ++ v)) ∧
      (∀ (w : FreeWord n),
        ∑ j : Fin n, foxDeriv α j w * ((α j : R) - 1) = (evalWord α w : R) - 1) ∧
      (∀ (j : Fin n) (u v : FreeWord n),
        foxDeriv α j (commWord u v) =
          (1 - (evalWord α (u ++ v ++ invWord u) : R)) * foxDeriv α j u +
          ((evalWord α u : R) - (evalWord α (commWord u v) : R)) * foxDeriv α j v)) ∧
    -- Part 2: Non-commutative and Wada twisted Alexander invariant of the trefoil knot 3₁
    ((∀ (R : Type) [Ring R] (A B : Rˣ),
      A * B * A = B * A * B →
      let α : Fin 2 → Rˣ := Fin.cases A (fun _ => B)
      foxDeriv α 0 trefoilRelator = 1 - (B : R) + (A : R) * (B : R) ∧
      foxDeriv α 1 trefoilRelator = -1 + (A : R) - (B : R) * (A : R) ∧
      foxDeriv α 0 trefoilRelator * ((A : R) - 1) +
        foxDeriv α 1 trefoilRelator * ((B : R) - 1) = 0) ∧
     (trefoilMatA * trefoilMatB * trefoilMatA = trefoilMatB * trefoilMatA * trefoilMatB ∧
      trefoilMatA * trefoilMatB ≠ trefoilMatB * trefoilMatA ∧
      Matrix.det trefoilMatA = 1 ∧ Matrix.det trefoilMatB = 1 ∧
      ∀ (R : Type) [CommRing R] (t : R),
        let A_R : Matrix (Fin 2) (Fin 2) R := trefoilMatA.map (Int.castRingHom R)
        let B_R : Matrix (Fin 2) (Fin 2) R := trefoilMatB.map (Int.castRingHom R)
        Matrix.det ((1 : Matrix (Fin 2) (Fin 2) R) - t • B_R + t ^ 2 • (A_R * B_R)) =
          (1 - t) ^ 2 * (1 + t ^ 2) ∧
        Matrix.det (t • B_R - (1 : Matrix (Fin 2) (Fin 2) R)) = (1 - t) ^ 2)) ∧
    -- Part 3: Seifert matrix Alexander polynomial symmetry, normalization, and knot examples
    ((∀ (g : ℕ) (V : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
      Matrix.det (V - V.transpose) = 1 →
      ∀ (R : Type) [CommRing R],
        seifertAlexander V (1 : R) = 1 ∧
        ∀ (u : Rˣ), (u : R) ^ (2 * g) * seifertAlexander V (((u⁻¹ : Rˣ) : R)) =
          seifertAlexander V (u : R)) ∧
     (Matrix.det (trefoilSeifert - trefoilSeifert.transpose) = 1 ∧
      Matrix.det (figureEightSeifert - figureEightSeifert.transpose) = 1 ∧
      ∀ (R : Type) [CommRing R] (t : R),
        seifertAlexander trefoilSeifert t = t ^ 2 - t + 1 ∧
        seifertAlexander figureEightSeifert t = -t ^ 2 + 3 * t - 1)) := by
  sorry

end OMA.S_mo_417294
