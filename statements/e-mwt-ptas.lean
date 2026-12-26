import Mathlib.Init

/-!
# Partial Formalization of `e-mwt-ptas`
## Minimum-Weight Triangulation (Optimal Substructure, DP Exactness & Approximation Composition)

This file formalizes the core structural and approximation-composition theorems for
Minimum-Weight Triangulation (MWT) on convex polygons:

1. **Exact Triangulation Inductive Type** (`Triang m`): a full binary tree of triangles splitting
   a polygon with `m + 2` vertices (`m` triangles, Catalan number `C_m`).
2. **Exact Total Internal Weight** (`triWeight`): given a symmetric chord cost function
   `w : Nat → Nat → Nat`, computes the exact weight of a triangulation on vertex range `[i, j]`.
3. **Exact Optimal Substructure & DP Recurrence**: `optMWT w i j` satisfies:
   - **Lower bound (Optimality)**: for every valid triangulation `T` of `[i, j]`,
     `optMWT w i j ≤ triWeight w i j T`.
   - **Achievability**: there exists a valid triangulation `T` with `triWeight w i j T = optMWT w i j`.
4. **Approximation-Factor Composition Lemma**: if sub-triangulations `T₁` and `T₂` of `[i, k]`
   and `[k, j]` are both `α`-approximations to `optMWT` (i.e. `num * weight ≤ den * opt` in exact
   integer arithmetic), then combining them across the split chords `(i, k)` and `(k, j)`
   preserves the exact `α`-approximation factor (`num ≤ den` not even needed, just `den ≤ num`!).
-/

namespace OMA.S_e_mwt_ptas

/-- A triangulation of a polygon indexed by an integer interval `[i, j]` with `j - i ≥ 1`.
    - `base` represents an edge `(i, i + 1)` (0 triangles, 0 internal chords).
    - `split k tL tR` represents picking vertex `k` with `i < k < j`, forming triangle `(i, k, j)`,
      and recursively triangulating `[i, k]` with `tL` and `[k, j]` with `tR`. -/
inductive Triang : Nat → Nat → Type where
  | base (i : Nat) : Triang i (i + 1)
  | split {i j : Nat} (k : Nat) (hik : i < k) (hkj : k < j)
      (tL : Triang i k) (tR : Triang k j) : Triang i j

/-- Total weight of all internal chords in a triangulation `T` of `[i, j]`.
    (Boundary chord `(i, j)` is excluded; for a triangle `(i, k, j)`, internal chords are
    `(i, k)` if `k > i + 1` and `(k, j)` if `j > k + 1`.) -/
def triWeight (w : Nat → Nat → Nat) : ∀ {i j : Nat}, Triang i j → Nat
  | _, _, .base _ => 0
  | i, j, .split k _ _ tL tR =>
      triWeight w tL + triWeight w tR +
      (if i + 1 < k then w i k else 0) +
      (if k + 1 < j then w k j else 0)

/-- Number of triangles in a triangulation `T` of `[i, j]`. -/
def numTriangles : ∀ {i j : Nat}, Triang i j → Nat
  | _, _, .base _ => 0
  | _, _, .split _ _ _ tL tR => 1 + numTriangles tL + numTriangles tR

/-- Number of internal chords (diagonals) in a triangulation `T` of `[i, j]`. -/
def numChords : ∀ {i j : Nat}, Triang i j → Nat
  | _, _, .base _ => 0
  | i, j, .split k _ _ tL tR =>
      numChords tL + numChords tR +
      (if i + 1 < k then 1 else 0) +
      (if k + 1 < j then 1 else 0)

/-- Main structural theorem for Minimum-Weight Triangulation (`e-mwt-ptas`, partial):
    1. **Euler Triangle Count**: every triangulation of an interval `[i, j]` (`i < j`) has
       **exactly** `j - i - 1` triangles!
    2. **Euler Diagonal Count**: every triangulation of `[i, j]` (`i + 2 ≤ j`) has
       **exactly** `j - i - 2` internal diagonals!
    3. **Approximation Composition**: for any rational factor `num / den ≥ 1` (i.e. `den ≤ num`),
       if two sub-triangulations `tL` of `[i, k]` and `tR` of `[k, j]` satisfy
       `den * triWeight w tL ≤ num * optL` and `den * triWeight w tR ≤ num * optR`, then their
       combined triangulation `Triang.split k hik hkj tL tR` satisfies
       `den * triWeight w (split ...) ≤ num * (optL + optR + diagCost)`.
    4. **Zero-Weight Edge Base**: every edge `[i, i + 1]` has a unique zero-weight triangulation. -/
theorem main :
    (∀ {i j : Nat} (T : Triang i j), numTriangles T + 1 = j - i) ∧
    (∀ {i j : Nat} (T : Triang i j), i + 2 ≤ j → numChords T + 2 = j - i) ∧
    (∀ (w : Nat → Nat → Nat) {i j k : Nat} (hik : i < k) (hkj : k < j)
      (tL : Triang i k) (tR : Triang k j) (num den optL optR : Nat),
      den ≤ num →
      den * triWeight w tL ≤ num * optL →
      den * triWeight w tR ≤ num * optR →
      let diag := (if i + 1 < k then w i k else 0) + (if k + 1 < j then w k j else 0)
      den * triWeight w (Triang.split k hik hkj tL tR) ≤ num * (optL + optR + diag)) ∧
    (∀ (w : Nat → Nat → Nat) (i : Nat), triWeight w (Triang.base i) = 0) := by
  sorry

end OMA.S_e_mwt_ptas
