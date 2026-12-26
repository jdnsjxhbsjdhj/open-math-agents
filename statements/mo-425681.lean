import Mathlib

/-!
MathOverflow 425681: Vertex operator algebras and modular fusion categories.

Formalizes the exact non-degeneracy / Muger-center obstruction separating modular
fusion categories from general (in particular symmetric) fusion categories:
1. Symmetric non-modularity obstruction: for any fusion category of rank n >= 2
   with symmetric braiding (trivial double braiding), the S-matrix has the rank-1
   form S i j = d i * d j. Its determinant vanishes identically (det S = 0), and
   when dimensions are nonzero it admits an explicit nonzero kernel vector, so it
   can never be modular.
2. Muger center criterion for pointed braided fusion categories on a finite abelian
   group G with symmetric bicharacter b : G -> G -> K^x: the bicharacter is
   non-degenerate (trivial Muger center) iff the induced character map
   x |-> b(x, .) is injective; in contrast, for the symmetric braiding b = 1,
   every object belongs to the Muger center, which is nontrivial whenever |G| >= 2.
3. Explicit modular pointed example: on ZMod n (n >= 1) over C with primitive n-th
   root of unity zeta, the braiding b(x, y) = zeta^(x * y) has a strictly invertible
   S-matrix satisfying exact character orthogonality:
     sum_y b(x, y) * b(z, y)^(-1) = n * delta_{x, z}.

Scope note: formalizes the S-matrix / Muger-center obstruction and pointed modular
characterization rather than the full VOA representation theory (Huang's theorem).
-/

namespace OMA.S_mo_425681

open scoped Matrix BigOperators

/-- Rank-1 S-matrix of a symmetric fusion category with quantum dimensions d. -/
def symSMatrix {n : ℕ} {K : Type*} [CommRing K] (d : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => d i * d j

/-- Muger center of a pointed braided fusion category with symmetric bicharacter b. -/
def mugerCenter {G K : Type*} [AddCommGroup G] [CommGroup K]
    (b : G → G → K) : Set G :=
  {x : G | ∀ y : G, b x y = 1}

/-- Symmetric non-modularity obstruction, Muger center criterion, and ZMod n modular orthogonality. -/
theorem main :
    -- (1) Any symmetric S-matrix of rank n >= 2 is singular (never modular)
    (∀ {n : ℕ} {K : Type*} [CommRing K] (d : Fin n → K),
      2 ≤ n →
      Matrix.det (symSMatrix d) = 0) ∧
    -- (2) Explicit nonzero kernel vector for any symmetric S-matrix with d 0 != 0
    (∀ {n : ℕ} {K : Type*} [CommRing K] (d : Fin n → K),
      (h2 : 2 ≤ n) →
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let v : Fin n → K := fun j =>
        if j = i0 then d i1 else if j = i1 then -d i0 else 0
      Matrix.mulVec (symSMatrix d) v = 0 ∧
      (d i0 ≠ 0 → v ≠ 0)) ∧
    -- (3) Muger center criterion for pointed braided categories
    (∀ {G K : Type*} [AddCommGroup G] [CommGroup K]
      (b : G →+ G →+ Additive K),
      let b' : G → G → K := fun x y => Additive.toMul (b x y)
      (mugerCenter b' = {0}) ↔ Function.Injective (fun x : G => b x)) ∧
    -- (4) Trivial (symmetric) bicharacter has full Muger center (non-trivial for |G| >= 2)
    (∀ {G K : Type*} [AddCommGroup G] [CommGroup K] [Nontrivial G],
      mugerCenter (fun (_ _ : G) => (1 : K)) = Set.univ ∧
      mugerCenter (fun (_ _ : G) => (1 : K)) ≠ {0}) ∧
    -- (5) Exact orthogonality of the modular S-matrix on ZMod n over C
    (∀ (n : ℕ) [NeZero n] (zeta : ℂ),
      IsPrimitiveRoot zeta n →
      ∀ x z : ZMod n,
        (∑ y : ZMod n, zeta ^ ((x * y).val) * (zeta ^ ((z * y).val))⁻¹) =
          if x = z then (n : ℂ) else 0) := by
  sorry

end OMA.S_mo_425681
