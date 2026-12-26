import Mathlib

/-!
# Conformal blocks for beginners: counting labels on a degenerate curve and the Verlinde formula

Source: https://mathoverflow.net/questions/115289

The post asks how to give the flavour of conformal blocks to algebraic geometers who are not specialists, without the
full definition, and suggests to use theta functions on smooth curves and the behaviour of the bundle under degeneration.
This file makes the second suggestion precise for SL_2 and level k, where everything can be done by counting.

The bundle of conformal blocks extends to the stable curves, and at a node its fibre is a sum over labels
`0, ..., k` put on the node (factorization). Repeating this, one gets to a curve all of whose components
are lines with three special points, which is given by a trivalent graph, and the rank of the bundle is the number of
admissible labels of the edges: the three labels at each vertex must satisfy `Adm`, that is the triangle inequalities,
an even sum, and sum at most 2k.

`rank k g L` is this number for a chain of g loops with n legs that carry the list of labels L. `N k i` is the matrix of
one vertex with a leg i, and `handle k` is the matrix of one loop.

`main` states, for every level k:
1. (The building block.) A line with three points of labels i, j, l has rank one if the triple is admissible and else zero.
2. The order of the marked points does not matter, and points with label 0 can be forgotten.
3. (Factorization at a node that does not separate the curve.)
4. (Factorization at a node that separates the curve.) By 3 and 4 the rank does not depend on the degeneration.
5. (Verlinde formula.) The rank is given by the matrix of the values of the sine function `S k`.
6. (First examples, without marked points.) In genus 1 the rank is k + 1. In genus 2 the two degenerate curves, two loops
   joined by an edge and two vertices joined by three edges, both give the binomial coefficient of k + 3 and 3. This is the
   number of monomials of degree k in 4 variables, in agreement with the theorem of Narasimhan and Ramanan that the moduli
   space of bundles is the projective space of dimension 3, so that conformal blocks are polynomials in 4 variables.
-/

namespace OMA.S_mo_115289

/-- The condition on the three labels at a vertex, for the level `k`. -/
def Adm (k a b c : ℕ) : Prop := 2 ∣ a + b + c ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k

instance (k a b c : ℕ) : Decidable (Adm k a b c) := by unfold Adm; infer_instance

/-- The matrix of a vertex with a leg of label `i`. -/
def N (k : ℕ) (i : Fin (k + 1)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ :=
  Matrix.of fun a b => if Adm k i a b then 1 else 0

/-- The matrix of a loop: two vertices joined by two edges, one of which has label `i`. -/
def handle (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ := ∑ i, N k i * N k i

/-- The rank of conformal blocks of level `k` for genus `g` and marked points with labels `L`. -/
def rank (k g : ℕ) (L : List (Fin (k + 1))) : ℕ := ((L.map (N k)).prod * handle k ^ g) 0 0

/-- The S-matrix. -/
noncomputable def S (k : ℕ) (i j : Fin (k + 1)) : ℝ :=
  Real.sqrt (2 / (k + 2)) * Real.sin (Real.pi * ((i : ℕ) + 1) * ((j : ℕ) + 1) / (k + 2))

theorem main : ∀ k : ℕ,
    -- 1. the building block
    (∀ i j l : Fin (k + 1), rank k 0 [i, j, l] = if Adm k i j l then 1 else 0) ∧
    -- 2. the marked points
    (∀ (g : ℕ) (L L' : List (Fin (k + 1))), L.Perm L' → rank k g L = rank k g L') ∧
    (∀ (g : ℕ) (L : List (Fin (k + 1))), rank k g (0 :: L) = rank k g L) ∧
    -- 3. a node that does not separate
    (∀ (g : ℕ) (L : List (Fin (k + 1))), rank k (g + 1) L = ∑ a, rank k g (a :: a :: L)) ∧
    -- 4. a node that separates
    (∀ (g h : ℕ) (L M : List (Fin (k + 1))),
      rank k (g + h) (L ++ M) = ∑ a, rank k g (a :: L) * rank k h (a :: M)) ∧
    -- 5. the Verlinde formula
    (∀ (g : ℕ) (L : List (Fin (k + 1))),
      (rank k g L : ℝ) = ∑ j, S k 0 j ^ (2 - 2 * (g : ℤ) - (L.length : ℤ)) * (L.map fun i => S k i j).prod) ∧
    -- 6. genus one and genus two
    rank k 1 [] = k + 1 ∧
    rank k 2 [] = (k + 3).choose 3 ∧
    Fintype.card {t : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) // Adm k t.1 t.2.1 t.2.2} = (k + 3).choose 3 := by
  sorry

end OMA.S_mo_115289
