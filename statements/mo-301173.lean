import Mathlib

/-!
MathOverflow 301173: Langlands dual and integrable representations.

Formalizes the exact algebraic mechanism of Langlands duality on root data and
its effect on Cartan matrices, Weyl reflections, and dominant integral weights:
1. Given a finite-rank root datum (integer pairing p, simple roots alpha_i, simple
   coroots alpha_i^vee with p(alpha_i, alpha_i^vee) = 2), define its Langlands dual
   by swapping roots/coroots and transposing the pairing. Then:
   - Langlands duality is a strict involution on the Cartan matrix: (A^T)^T = A,
   - the dual Cartan matrix is the transpose of the original: A^vee = A^T,
   - simple reflections are adjoint with respect to the pairing:
     p(s_i(x), s_i^vee(y)) = p(x, y),
   - both s_i and s_i^vee are involutions (s_i^2 = id).
2. Explicit non-simply-laced duality B_3 <-> C_3: A(B_3)^T = A(C_3), and A(B_3) is
   not conjugate to A(C_3) by any permutation matrix (distinguishing SO_7 from Sp_6).
3. Dominant integral weight lattice index for SL_2 <-> PGL_2: the dominant integral
   weights of SL_2 (k in Z with 0 <= k) strictly contain those of PGL_2 (k in Z with
   0 <= k and Even k) as an index-2 submonoid.

Scope note: formalizes the root-datum, Cartan-transpose, Weyl-reflection, and
dominant-weight lattice aspects of Langlands duality rather than the full geometric
Langlands correspondence.
-/

namespace OMA.S_mo_301173

open scoped Matrix BigOperators

/-- Simple reflection associated to a root alpha and coroot alpha^vee under pairing p. -/
def refl {X Xv : Type*} [AddCommGroup X] [AddCommGroup Xv]
    (p : X →+ Xv →+ ℤ) (a : X) (av : Xv) (x : X) : X :=
  x - p x av • a

/-- Dual simple reflection on the cocharacter lattice. -/
def dualRefl {X Xv : Type*} [AddCommGroup X] [AddCommGroup Xv]
    (p : X →+ Xv →+ ℤ) (a : X) (av : Xv) (y : Xv) : Xv :=
  y - p a y • av

/-- Cartan matrix of a family of simple roots and coroots. -/
def cartanMat {n : ℕ} {X Xv : Type*} [AddCommGroup X] [AddCommGroup Xv]
    (p : X →+ Xv →+ ℤ) (a : Fin n → X) (av : Fin n → Xv) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => p (a j) (av i)

/-- Cartan matrix of type B_3. -/
def cartanB3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -1, 0; -1, 2, -2; 0, -1, 2]

/-- Cartan matrix of type C_3. -/
def cartanC3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -1, 0; -1, 2, -1; 0, -2, 2]

/-- Root-datum Langlands duality, B_3/C_3 Cartan transpose, and SL_2/PGL_2 dominant weights. -/
theorem main :
    (∀ {n : ℕ} {X Xv : Type*} [AddCommGroup X] [AddCommGroup Xv]
      (p : X →+ Xv →+ ℤ) (a : Fin n → X) (av : Fin n → Xv),
      (∀ i : Fin n, p (a i) (av i) = 2) →
      let pDual : Xv →+ X →+ ℤ := AddMonoidHom.flip p
      -- (1) Dual Cartan matrix is the transpose
      cartanMat pDual av a = (cartanMat p a av)ᵀ ∧
      -- (2) Double dual restores the original Cartan matrix
      cartanMat (AddMonoidHom.flip pDual) a av = cartanMat p a av ∧
      -- (3) Simple reflections and dual reflections are involutions
      (∀ i x, refl p (a i) (av i) (refl p (a i) (av i) x) = x) ∧
      (∀ i y, dualRefl p (a i) (av i) (dualRefl p (a i) (av i) y) = y) ∧
      -- (4) Simple reflections preserve the pairing (Weyl duality)
      (∀ i x y, p (refl p (a i) (av i) x) (dualRefl p (a i) (av i) y) = p x y)) ∧
    -- (5) Explicit non-simply-laced duality B_3 <-> C_3
    (cartanB3ᵀ = cartanC3 ∧
      cartanC3ᵀ = cartanB3 ∧
      cartanB3 ≠ cartanC3 ∧
      (∀ σ : Equiv.Perm (Fin 3),
        Matrix.of (fun i j => cartanB3 (σ i) (σ j)) ≠ cartanC3)) ∧
    -- (6) SL_2 vs PGL_2 dominant integral weights (half-integer vs integer spins)
    (let domSL2 : Set ℤ := {w | 0 ≤ w}
     let domPGL2 : Set ℤ := {w | 0 ≤ w ∧ Even w}
     domPGL2 ⊂ domSL2 ∧
     (∀ w ∈ domSL2, w ∈ domPGL2 ↔ 2 ∣ w) ∧
     (1 : ℤ) ∈ domSL2 ∧ (1 : ℤ) ∉ domPGL2) := by
  sorry

end OMA.S_mo_301173
