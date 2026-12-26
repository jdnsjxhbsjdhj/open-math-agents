import Mathlib

namespace OMA.S_vertex_enumeration_polytopes

/-- The rational polyhedron defined by linear inequalities `A x ≤ b` in `ℚ^d`. -/
def polyhedron {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) : Set (Fin d → ℚ) :=
  {x | ∀ i : Fin m, A.mulVec x i ≤ b i}

/-- `v` is a vertex (extreme point) of `polyhedron A b` if `v ∈ P` and `v` is not a strict
convex combination of two distinct points of `P`. -/
def IsVertex {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (v : Fin d → ℚ) : Prop :=
  v ∈ polyhedron A b ∧
    ∀ x ∈ polyhedron A b, ∀ y ∈ polyhedron A b, ∀ t : ℚ,
      0 < t → t < 1 → v = t • x + (1 - t) • y → x = v ∧ y = v

/-- The boundedness predicate for a rational polyhedron `P = {x : A x ≤ b}`. -/
def IsBounded {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) : Prop :=
  ∃ R : ℚ, ∀ x ∈ polyhedron A b, ∀ j : Fin d, |x j| ≤ R

/-- Given a `d`-element subset `I` of row indices `Fin m`, test whether the `d × d`
submatrix `A_I` is nonsingular and whether its unique solution `x = A_I⁻¹ b_I`
(computed via adjugate / Cramer's rule) lies in `polyhedron A b`. -/
def basisCandidate {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (I : Finset (Fin m)) : Finset (Fin d → ℚ) :=
  if hI : I.card = d then
    let e := I.orderIsoOfFin hI
    let subA : Matrix (Fin d) (Fin d) ℚ := fun r c => A (e r).1 c
    let subB : Fin d → ℚ := fun r => b (e r).1
    if subA.det ≠ 0 then
      let x : Fin d → ℚ := subA.det⁻¹ • subA.adjugate.mulVec subB
      if ∀ i : Fin m, A.mulVec x i ≤ b i then {x} else ∅
    else ∅
  else ∅

/-- Explicit computable basis-enumeration algorithm for vertices of `P = {x : A x ≤ b}`:
evaluates all `m.choose d` subsets of `d` constraints and collects feasible basic solutions.
For every fixed dimension `d`, the number of candidate bases examined is `Nat.choose m d`,
which is polynomial in `m`. -/
def enumVertices {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    Finset (Fin d → ℚ) :=
  ((Finset.univ : Finset (Fin m)).powersetCard d).biUnion (basisCandidate A b)

/-- Fixed-dimension vertex enumeration theorem: for every dimension `d`, every `m`,
and every rational system `(A, b)`, the explicit computable algorithm `enumVertices A b`
lists precisely the set of all vertices of `polyhedron A b`, using at most `Nat.choose m d`
basis candidates (hence polynomial in `m` for every fixed dimension `d`, and bounding
the number of vertices by `Nat.choose m d`). -/
theorem main :
    ∀ (d m : ℕ) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
      (∀ v : Fin d → ℚ, v ∈ enumVertices A b ↔ IsVertex A b v) ∧
      (enumVertices A b).card ≤ Nat.choose m d := by
  sorry

end OMA.S_vertex_enumeration_polytopes
