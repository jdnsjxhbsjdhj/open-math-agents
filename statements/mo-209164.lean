import Mathlib

/-!
# Kinoshita–Terasaka Unions of Knots: Bordered Alexander Matrix Formula, Reducible Unions, Elementary-Ideal Cyclicity Obstruction, and the $9_{38}$ Trefoil-Union Analysis

Source: https://mathoverflow.net/questions/209164
- Question: "Union of knots and its Alexander polynomial"
  1. If the Alexander polynomial of a prime knot $K$ is divisible by the Alexander polynomials
     of other knots, must $K$ be a union of two knots with the same Alexander polynomial?
  2. If $K$ is a union of two knots with different Alexander polynomials, must $\Delta_K$ be
     irreducible?
  3. Specific problem: the knot $9_{38}$ has Alexander polynomial
     $\Delta_{9_{38}}(t) = 5 - 14t + 19t^2 - 14t^3 + 5t^4$, which is divisible by the trefoil
     polynomial $t^2 - t + 1$, yet its minimal Alexander matrix does not admit the special
     block form of a union of two trefoils.

Conventions & Scope:
This file formalizes four core algebraic theorems addressing the Kinoshita–Terasaka union
framework and the specific questions on $9_{38}$ and unions of knots:
1. **Bordered-Block Union Determinant Formula (Kinoshita–Terasaka Alexander Matrix)**:
   For any commutative ring $R$, square matrices $A_1 \in M_\alpha(R)$, $A_2 \in M_\beta(R)$,
   border vectors $u_1, v_1 \in R^\alpha$, $u_2, v_2 \in R^\beta$, and scalar $c \in R$, the
   bordered union presentation matrix
   $$M = \begin{pmatrix} A_1 & 0 & u_1 \\ 0 & A_2 & u_2 \\ v_1^T & v_2^T & c \end{pmatrix}$$
   has exact determinant
   $$\det(M) = c \det(A_1) \det(A_2) - \det(A_2) (v_1^T \operatorname{adj}(A_1) u_1)
               - \det(A_1) (v_2^T \operatorname{adj}(A_2) u_2).$$
2. **Common-Factor Divisibility Law & Counterexamples to Question 2**:
   - Every common divisor $d$ of $\det(A_1)$ and $\det(A_2)$ divides $\det(M)$; in particular,
     any union of two knots with equal Alexander polynomial $\Delta$ has $\Delta \mid \det(M)$.
   - Answering Question 2 in the negative at the Alexander-matrix level: even for distinct
     coprime knot polynomials $\Delta_{3_1}(t) = t^2 - t + 1$ and
     $\Delta_{4_1}(t) = t^2 - 3t + 1$, there exist non-trivial bordered union matrices whose
     determinant is symmetric, normalized ($\Delta(1) = \pm 1$), and **reducible** in
     $\mathbb{Z}[t]$ (e.g., $(t^2 - 3t + 1)(2t^2 - 3t + 2)$).
3. **Complete Factorization & Symmetric-Union Obstruction for $9_{38}$**:
   For $\Delta_{9_{38}}(t) = 5t^4 - 14t^3 + 19t^2 - 14t + 5 \in \mathbb{Z}[t]$ and
   $\Delta_{3_1}(t) = t^2 - t + 1$:
   - $\Delta_{9_{38}}(t) = (t^2 - t + 1)(5t^2 - 9t + 5)$;
   - Both $t^2 - t + 1$ and $5t^2 - 9t + 5$ are irreducible in $\mathbb{Z}[t]$;
   - $(t^2 - t + 1)^2 \nmid \Delta_{9_{38}}(t)$ and $\Delta_{9_{38}}(-1) = 57$ is not a square;
   - $\Delta_{9_{38}}(t)$ cannot be written as $\pm t^k p(t)^2$ for any $p \in \mathbb{Z}[t]$
     and $k \in \mathbb{N}$ (ruling out any symmetric union presentation $J \cup (-J)$).
4. **Second Elementary Ideal ($2 \times 2$ Minor) Obstruction for Bordered Union Matrices**:
   For a $3 \times 3$ bordered union matrix $M$ of two cyclic knots with Alexander polynomials
   $\Delta_1, \Delta_2$ sharing a common factor $d$, if $d \mid u_1 v_2$ and $d \mid u_2 v_1$
   (e.g., decoupled border entries), then $d$ divides every $2 \times 2$ minor of $M$;
   contrapositively, realizing a cyclic Alexander module ($E_2 = (1)$) as a union of two
   trefoils forces non-trivial off-diagonal coupling ($t^2 - t + 1 \nmid u_1 v_2$ or
   $t^2 - t + 1 \nmid u_2 v_1$).
-/

namespace OMA.S_mo_209164

open Polynomial

universe u

section BorderedUnion

/-- Bordered square matrix `[[A, u], [vᵀ, c]]` of size `(α ⊕ Unit) × (α ⊕ Unit)`. -/
def borderedMat {R : Type u} [CommRing R] {α : Type u}
    (A : Matrix α α R) (u v : α → R) (c : R) :
    Matrix (α ⊕ Unit) (α ⊕ Unit) R :=
  Matrix.fromBlocks A (Matrix.of fun i _ => u i) (Matrix.of fun _ j => v j)
    (Matrix.of fun _ _ => c)

/-- Kinoshita–Terasaka bordered block-union matrix
`[[A₁, 0, u₁], [0, A₂, u₂], [v₁ᵀ, v₂ᵀ, c]]` of size `((α ⊕ β) ⊕ Unit) × ((α ⊕ β) ⊕ Unit)`. -/
def unionMat {R : Type u} [CommRing R] {α β : Type u}
    (A₁ : Matrix α α R) (A₂ : Matrix β β R)
    (u₁ v₁ : α → R) (u₂ v₂ : β → R) (c : R) :
    Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) R :=
  borderedMat (Matrix.fromBlocks A₁ 0 0 A₂) (Sum.elim u₁ u₂) (Sum.elim v₁ v₂) c

/-- The `3 × 3` bordered union matrix of two cyclic knots with polynomials `Δ₁, Δ₂`. -/
def cyclicUnionMat {R : Type u} [CommRing R] (Δ₁ Δ₂ u₁ v₁ u₂ v₂ c : R) :
    Matrix (Fin 3) (Fin 3) R :=
  ![![Δ₁, 0, u₁],
    ![0, Δ₂, u₂],
    ![v₁, v₂, c]]

/-- A `2 × 2` minor of a `3 × 3` matrix obtained by deleting row `r` and column `s`. -/
def minor2x2 {R : Type u} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) (r s : Fin 3) : R :=
  (M.submatrix r.succAbove s.succAbove).det

end BorderedUnion

section KnotPolynomials

/-- Alexander polynomial of the trefoil knot `3₁`: `t² - t + 1`. -/
noncomputable def alex3_1 : Polynomial ℤ :=
  X ^ 2 - X + 1

/-- Alexander polynomial of the figure-eight knot `4₁`: `t² - 3t + 1`. -/
noncomputable def alex4_1 : Polynomial ℤ :=
  X ^ 2 - 3 * X + 1

/-- Alexander polynomial of the knot `9₃₈`: `5t⁴ - 14t³ + 19t² - 14t + 5`. -/
noncomputable def alex9_38 : Polynomial ℤ :=
  5 * X ^ 4 - 14 * X ^ 3 + 19 * X ^ 2 - 14 * X + 5

/-- The quadratic cofactor `5t² - 9t + 5` of `Δ_{9₃₈} / Δ_{3₁}`. -/
noncomputable def cofactor9_38 : Polynomial ℤ :=
  5 * X ^ 2 - 9 * X + 5

/-- Palindromic symmetry of a degree-`d` polynomial: `a_i = a_{d - i}` for all `i ≤ d`. -/
def IsPalindromic (d : ℕ) (p : Polynomial ℤ) : Prop :=
  p.natDegree = d ∧ ∀ i ≤ d, p.coeff i = p.coeff (d - i)

end KnotPolynomials

/-- Main theorem for `mo-209164`:
1. Exact Kinoshita–Terasaka bordered block-union determinant formula over any commutative ring.
2. Common-factor divisibility law (`d ∣ det A₁ → d ∣ det A₂ → d ∣ det (unionMat ...)`), plus
   an explicit counterexample to Question 2: a non-trivial bordered union of `3₁` and `4₁`
   whose determinant is palindromic, normalized (`|Δ(1)| = 1`), and reducible in `ℤ[t]`.
3. Complete factorization `alex9_38 = alex3_1 * cofactor9_38`, irreducibility of both factors
   in `ℤ[t]`, non-divisibility by `alex3_1 ^ 2`, and non-realizability of `alex9_38` as
   `± t^k * p(t)^2` (ruling out any symmetric union presentation of `9₃₈`).
4. Exact `2 × 2` minor divisibility obstruction for `3 × 3` bordered union matrices of cyclic
   knots sharing a common factor `d`. -/
theorem main :
    -- Part 1: Exact bordered-block union determinant formula
    (∀ (R : Type u) [CommRing R] (α β : Type u) [Fintype α] [DecidableEq α]
      [Fintype β] [DecidableEq β]
      (A₁ : Matrix α α R) (A₂ : Matrix β β R)
      (u₁ v₁ : α → R) (u₂ v₂ : β → R) (c : R),
      (unionMat A₁ A₂ u₁ v₁ u₂ v₂ c).det =
      c * A₁.det * A₂.det -
      A₂.det * (∑ i : α, ∑ j : α, v₁ i * A₁.adjugate i j * u₁ j) -
      A₁.det * (∑ i : β, ∑ j : β, v₂ i * A₂.adjugate i j * u₂ j)) ∧
    -- Part 2a: Common-factor divisibility law
    (∀ (R : Type u) [CommRing R] (α β : Type u) [Fintype α] [DecidableEq α]
      [Fintype β] [DecidableEq β]
      (A₁ : Matrix α α R) (A₂ : Matrix β β R)
      (u₁ v₁ : α → R) (u₂ v₂ : β → R) (c d : R),
      d ∣ A₁.det → d ∣ A₂.det → d ∣ (unionMat A₁ A₂ u₁ v₁ u₂ v₂ c).det) ∧
    -- Part 2b: Counterexample to Question 2 (reducible normalized palindromic union of 3₁ and 4₁)
    (∃ u₁ v₁ u₂ v₂ c : Polynomial ℤ,
      let Δ := (cyclicUnionMat alex3_1 alex4_1 u₁ v₁ u₂ v₂ c).det
      u₁ ≠ 0 ∧ v₁ ≠ 0 ∧
      IsPalindromic 4 Δ ∧
      (Δ.eval 1 = 1 ∨ Δ.eval 1 = -1) ∧
      ¬ Irreducible Δ) ∧
    -- Part 3: Factorization, irreducibility, square-freeness, and symmetric-union obstruction for 9₃₈
    (alex9_38 = alex3_1 * cofactor9_38 ∧
     Irreducible alex3_1 ∧
     Irreducible cofactor9_38 ∧
     ¬ (alex3_1 ^ 2 ∣ alex9_38) ∧
     (∀ (p : Polynomial ℤ) (k : ℕ),
       alex9_38 ≠ X ^ k * p ^ 2 ∧ alex9_38 ≠ -(X ^ k * p ^ 2))) ∧
    -- Part 4: Exact second elementary ideal (2×2 minor) divisibility characterization
    (∀ (R : Type u) [CommRing R] (Δ₁ Δ₂ u₁ v₁ u₂ v₂ c d : R),
      d ∣ Δ₁ → d ∣ Δ₂ →
      ((∀ r s : Fin 3, d ∣ minor2x2 (cyclicUnionMat Δ₁ Δ₂ u₁ v₁ u₂ v₂ c) r s) ↔
       (d ∣ u₁ * v₁ ∧ d ∣ u₂ * v₂ ∧ d ∣ u₁ * v₂ ∧ d ∣ u₂ * v₁))) := by
  sorry

end OMA.S_mo_209164
