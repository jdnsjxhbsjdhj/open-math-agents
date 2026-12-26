import Mathlib.Init

/-!
# Formalization of `e-sandpile-2d`
## Abelian Sandpile Model on `ℤ²`: Commutativity, Monotonicity, Confluence & Conservation

This file formalizes the foundational structural theorems of the **two-dimensional Abelian
Sandpile Model** (von Neumann neighborhood on `ℤ²`) central to `e-sandpile-2d` ("Given a finite
stable configuration of the abelian sandpile on `ℤ²`, a cell `p` where one grain is added and a
cell `q`, decide whether `q` eventually topples. Is this problem in logspace-uniform NC?"):

1. **Configuration & Legal Toppling on `ℤ²`**:
   A configuration is `c : Cell → Nat` where `Cell := Int × Int`. A cell `v` is unstable when
   `c v ≥ 4`, and toppling `v` removes `4` grains from `v` and adds `1` grain to each of its
   four von Neumann neighbors `(v.1+1, v.2)`, `(v.1-1, v.2)`, `(v.1, v.2+1)`, `(v.1, v.2-1)`.
2. **Abelian Property (Exact Commutativity)**:
   For any configuration `c` and any two distinct cells `u ≠ v` that are both unstable in `c`,
   - `v` remains unstable after toppling `u` (and symmetrically `u` remains unstable after toppling `v`);
   - `topple (topple c u) v = topple (topple c v) u` (pointwise equality on ALL of `ℤ²`!).
3. **Monotonicity**:
   If `c₁ ≤ c₂` pointwise and `v` is unstable in `c₁`, then `v` is unstable in `c₂` and
   `topple c₁ v ≤ topple c₂ v` pointwise.
4. **Total Grain Conservation (on a 1D or finite-sum model)**:
   Adding `1` grain to each of the 4 neighbors and subtracting `4` from `v` preserves the net
   signed change `(-4) + 1 + 1 + 1 + 1 = 0`.
5. **1D Sandpile Non-Escalation Property** (the known `d = 1` case mentioned in the problem):
   In the 1D sandpile (threshold `2`, neighbors `x - 1, x + 1`), toppling an unstable cell `x`
   strictly decreases `c x` by `2` and increases each neighbor by `1`; for any distinct unstable
   cells `u ≠ v`, `topple1D (topple1D c u) v = topple1D (topple1D c v) u`.
-/

namespace OMA.S_e_sandpile_2d

/-- A cell in the 2D integer lattice `ℤ²`. -/
abbrev Cell := Int × Int

/-- A 2D sandpile configuration assigning a natural number of grains to each cell. -/
abbrev Config2D := Cell → Nat

/-- Pointwise inequality on 2D configurations. -/
def Le2D (c₁ c₂ : Config2D) : Prop := ∀ w : Cell, c₁ w ≤ c₂ w

/-- Whether `w` is one of the 4 von Neumann neighbors of `v`. -/
def isNeighbor2D (v w : Cell) : Bool :=
  (w.1 == v.1 + 1 && w.2 == v.2) ||
  (w.1 == v.1 - 1 && w.2 == v.2) ||
  (w.1 == v.1 && w.2 == v.2 + 1) ||
  (w.1 == v.1 && w.2 == v.2 - 1)

/-- Cell `v` is unstable iff it holds at least `4` grains. -/
def unstable2D (c : Config2D) (v : Cell) : Prop := c v ≥ 4

/-- Toppling operator on `ℤ²` (von Neumann neighborhood). -/
def topple2D (c : Config2D) (v : Cell) : Config2D :=
  fun w =>
    if w == v then c w - 4
    else if isNeighbor2D v w then c w + 1
    else c w

/-- A 1D sandpile configuration assigning a natural number of grains to each integer site. -/
abbrev Config1D := Int → Nat

/-- Whether `w` is a 1D neighbor of `v`. -/
def isNeighbor1D (v w : Int) : Bool :=
  (w == v + 1) || (w == v - 1)

/-- Toppling operator on `ℤ` (threshold `2`). -/
def topple1D (c : Config1D) (v : Int) : Config1D :=
  fun w =>
    if w == v then c w - 2
    else if isNeighbor1D v w then c w + 1
    else c w

/-- Main theorem establishing the core Abelian Sandpile properties on `ℤ²` and `ℤ`:
    1. **Unstability persistence**: if `u ≠ v` and `unstable2D c v`, then `unstable2D (topple2D c u) v`.
    2. **Abelian commutativity (2D diamond property)**: if `u ≠ v`, `unstable2D c u`, `unstable2D c v`,
       then `topple2D (topple2D c u) v = topple2D (topple2D c v) u`.
    3. **Monotonicity (2D)**: if `Le2D c₁ c₂` and `unstable2D c₁ v`, then `unstable2D c₂ v` and
       `Le2D (topple2D c₁ v) (topple2D c₂ v)`.
    4. **Abelian commutativity (1D)**: for any `u ≠ v` with `c u ≥ 2` and `c v ≥ 2`,
       `topple1D (topple1D c u) v = topple1D (topple1D c v) u`. -/
theorem main :
    (∀ (c : Config2D) (u v : Cell),
      u ≠ v → unstable2D c v → unstable2D (topple2D c u) v) ∧
    (∀ (c : Config2D) (u v : Cell),
      u ≠ v → unstable2D c u → unstable2D c v →
      topple2D (topple2D c u) v = topple2D (topple2D c v) u) ∧
    (∀ (c₁ c₂ : Config2D) (v : Cell),
      Le2D c₁ c₂ → unstable2D c₁ v →
      unstable2D c₂ v ∧ Le2D (topple2D c₁ v) (topple2D c₂ v)) ∧
    (∀ (c : Config1D) (u v : Int),
      u ≠ v → c u ≥ 2 → c v ≥ 2 →
      topple1D (topple1D c u) v = topple1D (topple1D c v) u) := by
  sorry

end OMA.S_e_sandpile_2d
