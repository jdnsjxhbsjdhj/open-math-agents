import Mathlib

/-!
# Volodin Unipotent Subgroups, Elementary Matrices, and Steinberg Commutator Relations

Source: https://mathoverflow.net/questions/410561

This file formalizes the core matrix-group building blocks of Volodin's construction of algebraic
`K`-theory (`T_n^σ(R)` unipotent triangular subgroups and elementary matrices `e_{ij}(a)`),
underlying MathOverflow 410561 (*Generalisations of Volodin's construction of algebraic K-theory*):
1. **Volodin unipotent subgroups `T_n^σ(R)`:**
   For any commutative ring `R`, size `n : ℕ`, and permutation `σ : Equiv.Perm (Fin n)` (encoding
   a strict total order `i <σ j ↔ σ i < σ j` on `{0, ..., n - 1}`), define `IsVolodin σ A` for
   `A : Matrix (Fin n) (Fin n) R` by `∀ i, A i i = 1` and `∀ i j, σ j < σ i → A i j = 0`.
   Prove:
   - The identity matrix satisfies `IsVolodin σ 1`,
   - Closure under multiplication: `IsVolodin σ A → IsVolodin σ B → IsVolodin σ (A * B)`,
   - Strict upper-triangular part is nilpotent of index `n`: `(A - 1) ^ n = 0`,
   - Every `A` with `IsVolodin σ A` is invertible with `A.det = 1` and explicit inverse
     `∑ k ∈ Finset.range n, (-(A - 1)) ^ k`, which also satisfies `IsVolodin σ`.
   Thus `volodinSubgroup σ R : Subgroup (Matrix.GeneralLinearGroup (Fin n) R)` is a genuine
   subgroup of `GL_n(R)` (the Volodin building block `T_n^σ(R)`).
2. **Elementary matrices `elemMat i j a = 1 + single i j a` and Steinberg relations:**
   For any ring `R` and `i, j : Fin n` with `i ≠ j`, prove:
   - `elemMat i j 0 = 1`, `elemMat i j a * elemMat i j b = elemMat i j (a + b)`, and
     `elemMat i j a * elemMat i j (-a) = 1`,
   - **Steinberg relation 1 (commutator):** for pairwise distinct `i, j, k : Fin n`,
     `elemMat i j a * elemMat j k b * elemMat i j (-a) * elemMat j k (-b) = elemMat i k (a * b)`,
   - **Steinberg relation 2 (commutation):** for `i ≠ j`, `k ≠ l`, `i ≠ l`, `j ≠ k`,
     `elemMat i j a * elemMat k l b = elemMat k l b * elemMat i j a`,
   - **Volodin membership:** `IsVolodin σ (elemMat i j a) ↔ σ i < σ j ∨ a = 0`, and for any
     pairwise distinct `i, j, k : Fin n`, there exists `σ : Equiv.Perm (Fin n)` such that both
     `elemMat i j a` and `elemMat j k b` lie in `T_n^σ(R)` (and hence their commutator
     `elemMat i k (a * b)` does as well!).

Conventions:
- Uses `Matrix`, `Matrix.single`, `Equiv.Perm`, `Subgroup`, and `Finset` from Mathlib.

What is not stated:
- The simplicial nerve `⋃_σ BT_n^σ(R)`, Volodin's space `X(R)`, the homotopy equivalence
  `X(R) ≃ Ω BGL(R)^+`, and generalizations to Waldhausen or stable `∞`-categories are not
  formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_410561

universe u

/-- Predicate defining the Volodin unipotent subgroup `T_n^σ(R)` associated to a linear order `σ`. -/
def IsVolodin {n : ℕ} {R : Type u} [CommRing R] (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, A i i = 1) ∧ (∀ i j : Fin n, σ j < σ i → A i j = 0)

/-- Elementary matrix `e_{ij}(a) = I_n + a E_{ij}`. -/
def elemMat {n : ℕ} {R : Type u} [Ring R] (i j : Fin n) (a : R) :
    Matrix (Fin n) (Fin n) R :=
  1 + Matrix.single i j a

/-- Closure, nilpotency, unit/inverse, and determinant `1` of Volodin unipotent matrices `T_n^σ(R)`,
together with the elementary matrix group laws, Steinberg commutator relations, and simultaneous
membership in a Volodin subgroup. -/
theorem main : (∀ (R : Type u) [CommRing R] (n : ℕ) (σ : Equiv.Perm (Fin n)), IsVolodin σ (1 : Matrix (Fin n) (Fin n) R) ∧ (∀ A B : Matrix (Fin n) (Fin n) R, IsVolodin σ A → IsVolodin σ B → IsVolodin σ (A * B)) ∧ (∀ A : Matrix (Fin n) (Fin n) R, IsVolodin σ A → (A - 1) ^ n = 0 ∧ IsVolodin σ (∑ k ∈ Finset.range n, (-(A - 1)) ^ k) ∧ A * (∑ k ∈ Finset.range n, (-(A - 1)) ^ k) = 1 ∧ (∑ k ∈ Finset.range n, (-(A - 1)) ^ k) * A = 1 ∧ A.det = 1)) ∧ (∀ (R : Type u) [Ring R] (n : ℕ) (i j : Fin n), i ≠ j → (elemMat i j (0 : R) = 1) ∧ (∀ a b : R, elemMat i j a * elemMat i j b = elemMat i j (a + b)) ∧ (∀ a : R, elemMat i j a * elemMat i j (-a) = 1)) ∧ (∀ (R : Type u) [Ring R] (n : ℕ) (i j k : Fin n), i ≠ j → j ≠ k → i ≠ k → ∀ a b : R, elemMat i j a * elemMat j k b * elemMat i j (-a) * elemMat j k (-b) = elemMat i k (a * b)) ∧ (∀ (R : Type u) [Ring R] (n : ℕ) (i j k l : Fin n), i ≠ j → k ≠ l → i ≠ l → j ≠ k → ∀ a b : R, elemMat i j a * elemMat k l b = elemMat k l b * elemMat i j a) ∧ (∀ (R : Type u) [CommRing R] (n : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n), i ≠ j → ∀ a : R, IsVolodin σ (elemMat i j a) ↔ σ i < σ j ∨ a = 0) ∧ (∀ (R : Type u) [CommRing R] (n : ℕ) (i j k : Fin n), i ≠ j → j ≠ k → i ≠ k → ∃ σ : Equiv.Perm (Fin n), ∀ a b : R, IsVolodin σ (elemMat i j a) ∧ IsVolodin σ (elemMat j k b) ∧ IsVolodin σ (elemMat i k (a * b))) := by sorry

end OMA.S_mo_410561
