import Mathlib

/-!
# Are there workable numerical approaches for the pentagon equation?

Source: https://mathoverflow.net/questions/177123

A pentagon equation system arising from a fusion ring is a large system of complex polynomial
equations (typically of degree 3) together with unitarity constraints on the matrix entries
(the F-symbols). In practice such matrices are sparse (containing zero "holes") and share
complex variables across entries and their conjugates.

This formalization establishes a verified branch-and-bound numerical method with local
coordinate repair over the unit polydisc/box:
1. Sparse matrix specifications with holes and shared (possibly conjugated) complex variables
   expand symbolically to polynomial lists matching exact matrix multiplication and conjugate
   transpose (including the pentagon residual `A * B * C - D * E`).
2. Unitarity (`Uᴴ * U = 1`) forces every entry into the unit polydisc (`‖z‖ ≤ 1`) and hence
   the unit box (`|z.re| ≤ 1 ∧ |z.im| ≤ 1`).
3. A local coordinate repair step tries to reduce residuals on variables occurring in violated
   equations before subdividing the current box along a coordinate of a variable in a violated
   equation.
4. On the unit polydisc, the polynomial error across a box is bounded by the coefficient-weighted
   sum of occurrence radii, and recursion depth is bounded by a strictly decreasing halving budget.
5. Every run at tolerance `tol > 0` either returns a point in the unit polydisc (hence unit box)
   whose equation residuals are all `≤ tol`, or certifies that no exact solution exists in the
   unit polydisc.
6. By compactness of the unit polydisc, an exact solution exists if and only if the solver
   succeeds at every positive tolerance.
-/

namespace OMA.S_mo_177123

open scoped Matrix

/-- A factor in a complex polynomial term: a variable index and whether it is conjugated. -/
abbrev Factor (n : ℕ) := Fin n × Bool

/-- A monomial term `coeff * ∏ f ∈ factors, evalFactor x f`. -/
structure Term (n : ℕ) where
  coeff : ℂ
  factors : List (Factor n)

/-- A sparse complex polynomial represented as a sum of terms. -/
abbrev Poly (n : ℕ) := List (Term n)

/-- Evaluate a possibly conjugated variable factor. -/
def evalFactor {n : ℕ} (x : Fin n → ℂ) (f : Factor n) : ℂ :=
  if f.2 then starRingEnd ℂ (x f.1) else x f.1

/-- Evaluate a monomial term. -/
def evalTerm {n : ℕ} (x : Fin n → ℂ) (t : Term n) : ℂ :=
  t.coeff * (t.factors.map (evalFactor x)).prod

/-- Evaluate a polynomial residual. -/
def evalPoly {n : ℕ} (x : Fin n → ℂ) (p : Poly n) : ℂ :=
  (p.map (evalTerm x)).sum

/-- An entry of a sparse complex matrix allowing zero holes, constants, and shared
(possibly conjugated) variables. -/
inductive Entry (n : ℕ) where
  | zero : Entry n
  | const (c : ℂ) : Entry n
  | var (i : Fin n) (conj : Bool) : Entry n

/-- Conjugate an entry. -/
def conjEntry {n : ℕ} : Entry n → Entry n
  | .zero => .zero
  | .const c => .const (starRingEnd ℂ c)
  | .var i b => .var i (!b)

/-- Evaluate a sparse matrix entry. -/
def evalEntry {n : ℕ} (x : Fin n → ℂ) : Entry n → ℂ
  | .zero => 0
  | .const c => c
  | .var i b => evalFactor x (i, b)

/-- A sparse matrix specification with holes and shared complex variables. -/
abbrev MatrixSpec (n r c : ℕ) := Fin r → Fin c → Entry n

/-- Evaluate a sparse matrix specification to a concrete complex matrix. -/
def evalMatrix {n r c : ℕ} (x : Fin n → ℂ) (M : MatrixSpec n r c) :
    Matrix (Fin r) (Fin c) ℂ :=
  fun i j => evalEntry x (M i j)

/-- Symbolic conjugate transpose of a sparse matrix specification. -/
def conjTransposeSpec {n r c : ℕ} (M : MatrixSpec n r c) : MatrixSpec n c r :=
  fun i j => conjEntry (M j i)

/-- Convert a matrix entry to a polynomial list (holes vanish). -/
def entryToPoly {n : ℕ} : Entry n → Poly n
  | .zero => []
  | .const c => [⟨c, []⟩]
  | .var i b => [⟨1, [(i, b)]⟩]

/-- Multiply two terms symbolically. -/
def mulTerm {n : ℕ} (a b : Term n) : Term n :=
  ⟨a.coeff * b.coeff, a.factors ++ b.factors⟩

/-- Multiply two polynomials symbolically. -/
def mulPoly {n : ℕ} (p q : Poly n) : Poly n :=
  p.flatMap fun a => q.map (mulTerm a)

/-- Negate a polynomial symbolically. -/
def negPoly {n : ℕ} (p : Poly n) : Poly n :=
  p.map fun t => ⟨-t.coeff, t.factors⟩

/-- Symbolic matrix product entry `(A * B) i j`. -/
def expandMul {n r k c : ℕ} (A : MatrixSpec n r k) (B : MatrixSpec n k c)
    (i : Fin r) (j : Fin c) : Poly n :=
  (List.finRange k).flatMap fun m => mulPoly (entryToPoly (A i m)) (entryToPoly (B m j))

/-- Symbolic triple matrix product entry `(A * B * C) i j`. -/
def expandMul3 {n r k l c : ℕ} (A : MatrixSpec n r k) (B : MatrixSpec n k l)
    (C : MatrixSpec n l c) (i : Fin r) (j : Fin c) : Poly n :=
  (List.finRange l).flatMap fun m => mulPoly (expandMul A B i m) (entryToPoly (C m j))

/-- Symbolic pentagon residual entry `(A * B * C - D * E) i j`. -/
def pentagonResidual {n r k l s c : ℕ}
    (A : MatrixSpec n r k) (B : MatrixSpec n k l) (C : MatrixSpec n l c)
    (D : MatrixSpec n r s) (E : MatrixSpec n s c)
    (i : Fin r) (j : Fin c) : Poly n :=
  expandMul3 A B C i j ++ negPoly (expandMul D E i j)

/-- The closed unit polydisc in `ℂ^n`. -/
def unitPolydisc (n : ℕ) : Set (Fin n → ℂ) :=
  {x | ∀ i : Fin n, ‖x i‖ ≤ 1}

/-- The closed unit box `[-1, 1]^{2n}` in `ℂ^n`. -/
def unitBox (n : ℕ) : Set (Fin n → ℂ) :=
  {x | ∀ i : Fin n, |(x i).re| ≤ 1 ∧ |(x i).im| ≤ 1}

/-- Radial projection onto the closed unit disk in `ℂ`. -/
noncomputable def clampUnit (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then z else z / (‖z‖ : ℂ)

/-- Coordinatewise projection onto the unit polydisc. -/
noncomputable def clampVec {n : ℕ} (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i => clampUnit (x i)

/-- An axis-aligned box in `ℂ^n` represented by center and nonnegative real/imaginary radii. -/
structure Box (n : ℕ) where
  center : Fin n → ℂ
  reRad : Fin n → ℝ
  imRad : Fin n → ℝ
  reRad_nonneg : ∀ i, 0 ≤ reRad i
  imRad_nonneg : ∀ i, 0 ≤ imRad i

/-- Membership of a point `x : Fin n → ℂ` in a box. -/
def Box.mem {n : ℕ} (B : Box n) (x : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, |(x i).re - (B.center i).re| ≤ B.reRad i ∧
               |(x i).im - (B.center i).im| ≤ B.imRad i

/-- Per-variable norm radius bound `reRad i + imRad i`. -/
def Box.rad {n : ℕ} (B : Box n) (i : Fin n) : ℝ :=
  B.reRad i + B.imRad i

/-- The initial unit box covering `unitBox n` (and hence `unitPolydisc n`). -/
def unitBoxInit (n : ℕ) : Box n where
  center := fun _ => 0
  reRad := fun _ => 1
  imRad := fun _ => 1
  reRad_nonneg := fun _ => zero_le_one
  imRad_nonneg := fun _ => zero_le_one

/-- Bisect a box along the real (`isIm = false`) or imaginary (`isIm = true`) coordinate of `i`. -/
noncomputable def Box.split {n : ℕ} (B : Box n) (i : Fin n) (isIm : Bool) : Box n × Box n :=
  if isIm then
    let h := B.imRad i / 2
    let lo : Box n := {
      center := Function.update B.center i ⟨(B.center i).re, (B.center i).im - h⟩
      reRad := B.reRad
      imRad := Function.update B.imRad i h
      reRad_nonneg := B.reRad_nonneg
      imRad_nonneg := fun j => by
        by_cases hj : j = i
        · subst hj; simpa [h] using div_nonneg (B.imRad_nonneg j) (by norm_num)
        · simp [Function.update_of_ne hj, B.imRad_nonneg j] }
    let hi : Box n := {
      center := Function.update B.center i ⟨(B.center i).re, (B.center i).im + h⟩
      reRad := B.reRad
      imRad := Function.update B.imRad i h
      reRad_nonneg := B.reRad_nonneg
      imRad_nonneg := fun j => by
        by_cases hj : j = i
        · subst hj; simpa [h] using div_nonneg (B.imRad_nonneg j) (by norm_num)
        · simp [Function.update_of_ne hj, B.imRad_nonneg j] }
    (lo, hi)
  else
    let h := B.reRad i / 2
    let lo : Box n := {
      center := Function.update B.center i ⟨(B.center i).re - h, (B.center i).im⟩
      reRad := Function.update B.reRad i h
      imRad := B.imRad
      reRad_nonneg := fun j => by
        by_cases hj : j = i
        · subst hj; simpa [h] using div_nonneg (B.reRad_nonneg j) (by norm_num)
        · simp [Function.update_of_ne hj, B.reRad_nonneg j]
      imRad_nonneg := B.imRad_nonneg }
    let hi : Box n := {
      center := Function.update B.center i ⟨(B.center i).re + h, (B.center i).im⟩
      reRad := Function.update B.reRad i h
      imRad := B.imRad
      reRad_nonneg := fun j => by
        by_cases hj : j = i
        · subst hj; simpa [h] using div_nonneg (B.reRad_nonneg j) (by norm_num)
        · simp [Function.update_of_ne hj, B.reRad_nonneg j]
      imRad_nonneg := B.imRad_nonneg }
    (lo, hi)

/-- Error bound on a monomial term: coefficient norm times sum of occurrence radii. -/
noncomputable def termRadiusBound {n : ℕ} (r : Fin n → ℝ) (t : Term n) : ℝ :=
  ‖t.coeff‖ * (t.factors.map (fun f => r f.1)).sum

/-- Error bound on a polynomial: sum of its term radius bounds. -/
noncomputable def polyRadiusBound {n : ℕ} (r : Fin n → ℝ) (p : Poly n) : ℝ :=
  (p.map (termRadiusBound r)).sum

/-- Weight (Lipschitz constant on the unit polydisc) of a polynomial. -/
noncomputable def polyWeight {n : ℕ} (p : Poly n) : ℝ :=
  (p.map fun t => ‖t.coeff‖ * (t.factors.length : ℝ)).sum

/-- Maximum weight over a system of equations (lower-bounded by `1` so division is positive). -/
noncomputable def systemWeight {n : ℕ} (eqs : List (Poly n)) : ℝ :=
  eqs.foldl (fun acc p => max acc (polyWeight p)) 1

/-- Target coordinate radius threshold ensuring `polyRadiusBound B.rad p ≤ tol` when all
real and imaginary radii are at most `δ`. -/
noncomputable def targetDelta {n : ℕ} (eqs : List (Poly n)) (tol : ℝ) : ℝ :=
  tol / (2 * systemWeight eqs)

/-- Number of halvings needed to reduce a radius `r` to at most `δ`. -/
noncomputable def halvingsNeeded (δ r : ℝ) : ℕ :=
  if r ≤ δ then 0 else Nat.clog 2 (Nat.ceil (r / δ))

/-- Total halving depth budget of a box with respect to threshold `δ`. -/
noncomputable def radiusBudget {n : ℕ} (δ : ℝ) (B : Box n) : ℕ :=
  ∑ i : Fin n, (halvingsNeeded δ (B.reRad i) + halvingsNeeded δ (B.imRad i))

/-- Sum of squared residual norms of a polynomial system. -/
noncomputable def residualEnergy {n : ℕ} (eqs : List (Poly n)) (x : Fin n → ℂ) : ℝ :=
  (eqs.map fun p => ‖evalPoly x p‖ ^ 2).sum

/-- Variables occurring in a polynomial. -/
def polyVars {n : ℕ} (p : Poly n) : List (Fin n) :=
  p.flatMap fun t => t.factors.map Prod.fst

open scoped Classical in
/-- Try to improve a candidate point inside `unitPolydisc n` by repairing a single variable
from a violated equation (returns a point in `unitPolydisc n` with no worse residual energy). -/
noncomputable def localRepair {n : ℕ} (eqs : List (Poly n)) (tol : ℝ)
    (c : Fin n → ℂ) : Fin n → ℂ :=
  if h : ∃ p ∈ eqs, tol < ‖evalPoly c p‖ then
    let p := Classical.choose h
    if h2 : ∃ i ∈ polyVars p, ∃ z : ℂ, ‖z‖ ≤ 1 ∧
        residualEnergy eqs (Function.update c i z) < residualEnergy eqs c then
      let i := Classical.choose h2
      let z := Classical.choose (Classical.choose_spec h2).2
      Function.update c i z
    else c
  else c

open scoped Classical in
/-- Branch-and-bound solver with local coordinate repair and decreasing radius budget.
Given equations `eqs`, tolerance `tol`, halving threshold `δ`, remaining fuel, and box `B`,
returns `some y` with `y ∈ unitPolydisc n` and all residuals `≤ tol`, or `none` certifying
that no exact solution lies in `B ∩ unitPolydisc n`. -/
noncomputable def solveBox {n : ℕ} (eqs : List (Poly n)) (tol δ : ℝ) :
    ℕ → Box n → Option (Fin n → ℂ)
  | 0, B =>
      let c := clampVec B.center
      let y := localRepair eqs tol c
      if ∀ p ∈ eqs, ‖evalPoly y p‖ ≤ tol then some y
      else if ∀ p ∈ eqs, ‖evalPoly c p‖ ≤ tol then some c
      else none
  | fuel + 1, B =>
      let c := clampVec B.center
      let y := localRepair eqs tol c
      if ∀ p ∈ eqs, ‖evalPoly y p‖ ≤ tol then some y
      else if ∀ p ∈ eqs, ‖evalPoly c p‖ ≤ tol then some c
      else if ∃ p ∈ eqs, polyRadiusBound B.rad p < ‖evalPoly c p‖ then none
      else if hsplit : ∃ p ∈ eqs, ∃ i ∈ polyVars p, δ < B.reRad i ∨ δ < B.imRad i then
        let i := Classical.choose (Classical.choose_spec hsplit).2
        let isIm := !(δ < B.reRad i)
        let (lo, hi) := B.split i isIm
        match solveBox eqs tol δ fuel lo with
        | some sol => some sol
        | none => solveBox eqs tol δ fuel hi
      else none

/-- Top-level solver on the unit box with depth budget `radiusBudget (targetDelta eqs tol) (unitBoxInit n)`. -/
noncomputable def solvePentagon {n : ℕ} (eqs : List (Poly n)) (tol : ℝ) :
    Option (Fin n → ℂ) :=
  let δ := targetDelta eqs tol
  let B₀ := unitBoxInit n
  solveBox eqs tol δ (radiusBudget δ B₀) B₀

/-- Main theorem combining steps 1–6:
1. Symbolic expansion of sparse matrix conjugate transpose and pentagon residual matches exact
   matrix operations.
2. Unitarity forces every entry into the unit polydisc and unit box.
3. Local coordinate repair preserves membership in the unit polydisc and never increases residual
   energy.
4. On the unit polydisc, polynomial variation is bounded by the weighted sum of occurrence radii,
   and each subdivision strictly decreases the radius budget.
5. Every run at tolerance `tol > 0` either returns an approximate solution in the unit polydisc
   (hence unit box) within tolerance `tol`, or proves that no exact solution exists in the unit
   polydisc.
6. An exact solution exists in the unit polydisc if and only if the solver succeeds at every
   positive tolerance. -/
theorem main :
    (∀ {n r k l s c : ℕ} (x : Fin n → ℂ)
        (M : MatrixSpec n r c)
        (A : MatrixSpec n r k) (B : MatrixSpec n k l) (C : MatrixSpec n l c)
        (D : MatrixSpec n r s) (E : MatrixSpec n s c),
        evalMatrix x (conjTransposeSpec M) = (evalMatrix x M)ᴴ ∧
        (∀ i j, evalPoly x (pentagonResidual A B C D E i j) =
          (evalMatrix x A * evalMatrix x B * evalMatrix x C -
            evalMatrix x D * evalMatrix x E) i j)) ∧
    (∀ {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ),
        Uᴴ * U = 1 → ∀ i j : Fin d, ‖U i j‖ ≤ 1 ∧ |(U i j).re| ≤ 1 ∧ |(U i j).im| ≤ 1) ∧
    (∀ {n : ℕ} (eqs : List (Poly n)) (tol : ℝ) (c : Fin n → ℂ),
        c ∈ unitPolydisc n →
        localRepair eqs tol c ∈ unitPolydisc n ∧
        residualEnergy eqs (localRepair eqs tol c) ≤ residualEnergy eqs c) ∧
    (∀ {n : ℕ} (x y : Fin n → ℂ) (r : Fin n → ℝ) (p : Poly n),
        x ∈ unitPolydisc n → y ∈ unitPolydisc n →
        (∀ i, ‖x i - y i‖ ≤ r i) →
        ‖evalPoly x p - evalPoly y p‖ ≤ polyRadiusBound r p) ∧
    (∀ {n : ℕ} (δ : ℝ) (B : Box n) (i : Fin n) (isIm : Bool),
        0 < δ → (if isIm then δ < B.imRad i else δ < B.reRad i) →
        radiusBudget δ (B.split i isIm).1 < radiusBudget δ B ∧
        radiusBudget δ (B.split i isIm).2 < radiusBudget δ B) ∧
    (∀ {n : ℕ} (eqs : List (Poly n)) (tol : ℝ), 0 < tol →
        match solvePentagon eqs tol with
        | some y => y ∈ unitPolydisc n ∧ y ∈ unitBox n ∧ ∀ p ∈ eqs, ‖evalPoly y p‖ ≤ tol
        | none => ¬ ∃ x ∈ unitPolydisc n, ∀ p ∈ eqs, evalPoly x p = 0) ∧
    (∀ {n : ℕ} (eqs : List (Poly n)),
        (∃ x ∈ unitPolydisc n, ∀ p ∈ eqs, evalPoly x p = 0) ↔
          ∀ tol : ℝ, 0 < tol → (solvePentagon eqs tol).isSome) := by
  sorry

end OMA.S_mo_177123
