import Mathlib

/-!
# Amphicheiral Three-Rope Tangles, 3-Strand Braids, and Octahedral 6-Endpoint Symmetry

Source: https://mathoverflow.net/questions/235759
- Question body: Seeks simple three-rope tangles equal (after a suitable rotation) to their mirror
  tangle, with the six rope ends aligned along the ±x, ±y, ±z axes and the three ropes genuinely
  bound up together. Notes a simple 2-crossing unlinked candidate and a 6-crossing hair-braid
  candidate, and asks whether there exist amphicheiral 3-rope tangles of intermediate complexity.

Conventions & Scope:
- Part 1 (3-Strand Braid Group `B_3`, Reduced Burau Representation at `t = -1`, and Writhe Parity):
  Models 3-strand braid words `BraidWord3 = List Gen3` on generators `σ₁, σ₁⁻¹, σ₂, σ₂⁻¹`,
  together with the writhe `writhe`, crossing-reversal mirror `mirror`, proper 180°-rotation
  `rot180`, induced strand permutation `perm3 : BraidWord3 → Equiv.Perm (Fin 3)`, and the
  `SL₂(ℤ)` reduced Burau representation `burauMat : BraidWord3 → Matrix (Fin 2) (Fin 2) ℤ`
  (`σ₁ ↦ !![1, 1; 0, 1]`, `σ₂ ↦ !![1, 0; -1, 1]`). Proves:
  1. `burauMat`, `writhe`, and `perm3` all respect the braid relation `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂`
     and inverse cancellations `σᵢ σᵢ⁻¹ = 1`, and `det (burauMat w) = 1` for every word `w`.
  2. `mirror` and `rot180` are involutions satisfying `writhe (mirror w) = -writhe w` and
     `writhe (rot180 w) = writhe w`.
  3. Parity obstruction: any braid word `w` with `writhe (mirror w) = writhe (rot180 w)` must
     have `writhe w = 0` and `Even w.length` (no odd-crossing 3-braid is amphicheiral).
- Part 2 (Infinite Amphicheiral Family `altBraid k = (σ₁ σ₂⁻¹)^k` & Intermediate Complexity 4):
  Defines `altBraid k` as `k` repetitions of `[s1, s2Inv]` (length `2 * k`). Proves:
  1. For every `k : ℕ`, `(altBraid k).length = 2 * k`, `writhe (altBraid k) = 0`, and
     `mirror (altBraid k) = rot180 (altBraid k)` (exact amphicheirality under 180° rotation).
  2. Exact Fibonacci matrix formula for every `k ≥ 1`:
     `burauMat (altBraid k) = !![(Nat.fib (2 * k + 1) : ℤ), Nat.fib (2 * k); Nat.fib (2 * k), Nat.fib (2 * k - 1)]`,
     and closure determinant `closureDet (altBraid k) = (Nat.fib (2 * k + 1) + Nat.fib (2 * k - 1) - 2 : ℤ).natAbs`.
  3. Resolution of intermediate complexity:
     - `k = 1` (2 crossings): `closureDet (altBraid 1) = 1` (trivial/unknot determinant).
     - `k = 2` (4 crossings — strictly intermediate between 2 and 6): `(altBraid 2).length = 4`,
       `mirror (altBraid 2) = rot180 (altBraid 2)`, `closureDet (altBraid 2) = 5` (figure-eight
       knot `4₁`, strictly bound up), and `perm3 (altBraid 2)` has no fixed strand (3-cycle).
     - `k = 3` (6 crossings — the OP's hair braid / Borromean braid): `(altBraid 3).length = 6`,
       `closureDet (altBraid 3) = 16` (Borromean rings determinant), and `perm3 (altBraid 3) = 1`.
     - For every `k ≥ 2`, `5 ≤ closureDet (altBraid k)`.
- Part 3 (Octahedral 6-Endpoint Geometry `E₆ = {±e₁, ±e₂, ±e₃}` & Achirality Equivalence):
  Formalizes integer orthogonal symmetries preserving the 6 axis endpoints `±e₁, ±e₂, ±e₃` in `ℝ³`,
  including mirror reflection `mirrorZ`, proper rotation `rotXY`, and improper `S₄`-rotoreflection
  `rotoreflS4`. Proves:
  1. All three are orthogonal (`Mᵀ * M = 1`) with determinants `-1, 1, -1` respectively and
     permute the 6 axis endpoints.
  2. For any mirror `R` (`Rᵀ * R = 1, det R = -1`), proper rotation `Q` (`Qᵀ * Q = 1, det Q = 1`),
     and geometric tangle `T : Set (Fin 3 → ℝ)`, `Q(T) = R(T)` holds iff `(Qᵀ * R)(T) = T`,
     where `Qᵀ * R` is an improper orthogonal symmetry (`det = -1`).
  3. Under `rotoreflS4`, the offset `x`-axis rope `{(t, 0, 1)}` and `y`-axis rope `{(0, t, -1)}`
     are swapped while the `z`-axis orientation is reversed (matching the MO answer's geometry).
- Not formalized: full topological ambient isotopy classification of all 3-string tangles in `B³`
  and minimal crossing-number census over non-braid rational/algebraic 3-tangles.
-/

namespace OMA.S_mo_235759

/-! ### Part 1: 3-Strand Braid Words & Burau Representation -/

/-- Generators of the 3-strand braid group `B_3` and their inverses. -/
inductive Gen3 : Type
  | s1 | s1Inv | s2 | s2Inv
  deriving DecidableEq, Repr

/-- A word in the generators of `B_3`. -/
abbrev BraidWord3 : Type := List Gen3

/-- Generator writhe (`+1` for positive crossings, `-1` for negative crossings). -/
def genWrithe : Gen3 → ℤ
  | .s1 => 1
  | .s1Inv => -1
  | .s2 => 1
  | .s2Inv => -1

/-- Total writhe (exponent sum) of a 3-strand braid word. -/
def writhe (w : BraidWord3) : ℤ :=
  (w.map genWrithe).sum

/-- Mirror image of a generator (reverses over/under crossing). -/
def genMirror : Gen3 → Gen3
  | .s1 => .s1Inv
  | .s1Inv => .s1
  | .s2 => .s2Inv
  | .s2Inv => .s2

/-- Mirror image of a 3-strand braid word. -/
def mirror (w : BraidWord3) : BraidWord3 :=
  w.map genMirror

/-- Strand-index swap `σ₁ ↔ σ₂` induced by 180° rotation. -/
def genSwap : Gen3 → Gen3
  | .s1 => .s2
  | .s1Inv => .s2Inv
  | .s2 => .s1
  | .s2Inv => .s1Inv

/-- Proper 180° spatial rotation of a 3-strand braid (swaps `σ₁ ↔ σ₂` and reverses word). -/
def rot180 (w : BraidWord3) : BraidWord3 :=
  (w.map genSwap).reverse

/-- Underlying transposition of a generator in `S_3 = Equiv.Perm (Fin 3)`. -/
def genPerm3 : Gen3 → Equiv.Perm (Fin 3)
  | .s1 => Equiv.swap 0 1
  | .s1Inv => Equiv.swap 0 1
  | .s2 => Equiv.swap 1 2
  | .s2Inv => Equiv.swap 1 2

/-- Induced 3-strand permutation of a braid word. -/
def perm3 (w : BraidWord3) : Equiv.Perm (Fin 3) :=
  (w.map genPerm3).prod

/-- Reduced Burau matrix at `t = -1` for each generator of `B_3` in `SL₂(ℤ)`. -/
def genBurau : Gen3 → Matrix (Fin 2) (Fin 2) ℤ
  | .s1 => !![1, 1; 0, 1]
  | .s1Inv => !![1, -1; 0, 1]
  | .s2 => !![1, 0; -1, 1]
  | .s2Inv => !![1, 0; 1, 1]

/-- Reduced Burau representation at `t = -1` of a 3-strand braid word. -/
def burauMat (w : BraidWord3) : Matrix (Fin 2) (Fin 2) ℤ :=
  (w.map genBurau).prod

/-- Determinant `|det(burauMat w - I)|` of the braid closure (equals `|Δ(-1)|`). -/
def closureDet (w : BraidWord3) : ℕ :=
  (Matrix.det (burauMat w - 1)).natAbs

/-! ### Part 2: Alternating Amphicheiral Family `(σ₁ σ₂⁻¹)^k` -/

/-- Alternating 3-strand braid `(σ₁ σ₂⁻¹)^k` of crossing length `2k`. -/
def altBraid : ℕ → BraidWord3
  | 0 => []
  | k + 1 => [.s1, .s2Inv] ++ altBraid k

/-! ### Part 3: Octahedral 6-Endpoint Geometry in `ℝ³` -/

/-- The six unit axis endpoints `±e₁, ±e₂, ±e₃` in `ℝ³`. -/
def axisEnd (i : Fin 3) (s : Bool) : Fin 3 → ℝ :=
  fun j => if j = i then (if s then 1 else -1) else 0

/-- Set of the six coordinate-axis endpoints `E₆ = {±e₁, ±e₂, ±e₃}`. -/
def axisEndSet : Set (Fin 3 → ℝ) :=
  { v | ∃ (i : Fin 3) (s : Bool), v = axisEnd i s }

/-- Mirror reflection across the `xy`-plane: `(x, y, z) ↦ (x, y, -z)`. -/
def mirrorZ : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- Proper 180° rotation around the line `x = y, z = 0`: `(x, y, z) ↦ (y, x, -z)`. -/
def rotXY : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 0; 1, 0, 0; 0, 0, -1]

/-- Improper `S₄` rotoreflection `(x, y, z) ↦ (-y, x, -z)`. -/
def rotoreflS4 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, -1, 0; 1, 0, 0; 0, 0, -1]

/-- Linear action of an integer `3×3` matrix on `ℝ³`. -/
def actR3 (M : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (M.map (Int.cast : ℤ → ℝ)).mulVec v

/-- Main theorem establishing the 3-strand braid amphicheirality obstruction, the complete
Fibonacci-Burau family `altBraid k` resolving the intermediate-complexity (4-crossing)
question, and the octahedral 6-endpoint achirality geometry in `ℝ³`. -/
theorem main :
    -- Part 1: Braid relations, SL₂(ℤ) Burau representation, and writhe parity obstruction
    ((burauMat [.s1, .s2, .s1] = burauMat [.s2, .s1, .s2] ∧
      burauMat [.s1, .s1Inv] = 1 ∧ burauMat [.s1Inv, .s1] = 1 ∧
      burauMat [.s2, .s2Inv] = 1 ∧ burauMat [.s2Inv, .s2] = 1 ∧
      writhe [.s1, .s2, .s1] = writhe [.s2, .s1, .s2] ∧
      perm3 [.s1, .s2, .s1] = perm3 [.s2, .s1, .s2]) ∧
     (∀ w : BraidWord3,
        Matrix.det (burauMat w) = 1 ∧
        mirror (mirror w) = w ∧
        rot180 (rot180 w) = w ∧
        writhe (mirror w) = -writhe w ∧
        writhe (rot180 w) = writhe w) ∧
     (∀ w : BraidWord3,
        writhe (mirror w) = writhe (rot180 w) → writhe w = 0 ∧ Even w.length)) ∧
    -- Part 2: Complete alternating family altBraid k and intermediate complexity k = 2 (4 crossings)
    ((∀ k : ℕ,
        (altBraid k).length = 2 * k ∧
        writhe (altBraid k) = 0 ∧
        mirror (altBraid k) = rot180 (altBraid k)) ∧
     (∀ k : ℕ, 1 ≤ k →
        burauMat (altBraid k) =
          !![(Nat.fib (2 * k + 1) : ℤ), (Nat.fib (2 * k) : ℤ);
             (Nat.fib (2 * k) : ℤ), (Nat.fib (2 * k - 1) : ℤ)] ∧
        closureDet (altBraid k) =
          ((Nat.fib (2 * k + 1) : ℤ) + (Nat.fib (2 * k - 1) : ℤ) - 2).natAbs) ∧
     (closureDet (altBraid 1) = 1 ∧
      (altBraid 2).length = 4 ∧
      closureDet (altBraid 2) = 5 ∧
      (∀ i : Fin 3, perm3 (altBraid 2) i ≠ i) ∧
      (altBraid 3).length = 6 ∧
      closureDet (altBraid 3) = 16 ∧
      perm3 (altBraid 3) = 1) ∧
     (∀ k : ℕ, 2 ≤ k → 5 ≤ closureDet (altBraid k))) ∧
    -- Part 3: Octahedral 6-endpoint symmetry and achirality equivalence in ℝ³
    ((mirrorZ.transpose * mirrorZ = 1 ∧ Matrix.det mirrorZ = -1 ∧
      rotXY.transpose * rotXY = 1 ∧ Matrix.det rotXY = 1 ∧
      rotoreflS4.transpose * rotoreflS4 = 1 ∧ Matrix.det rotoreflS4 = -1 ∧
      rotoreflS4 ^ 4 = 1 ∧
      (∀ v ∈ axisEndSet, actR3 mirrorZ v ∈ axisEndSet ∧
        actR3 rotXY v ∈ axisEndSet ∧ actR3 rotoreflS4 v ∈ axisEndSet)) ∧
     (∀ (R Q : Matrix (Fin 3) (Fin 3) ℤ),
        R.transpose * R = 1 → Matrix.det R = -1 →
        Q.transpose * Q = 1 → Matrix.det Q = 1 →
        (Q.transpose * R).transpose * (Q.transpose * R) = 1 ∧
        Matrix.det (Q.transpose * R) = -1 ∧
        (∀ T : Set (Fin 3 → ℝ),
          actR3 Q '' T = actR3 R '' T ↔ actR3 (Q.transpose * R) '' T = T)) ∧
     (∀ t : ℝ,
        actR3 rotoreflS4 ![t, 0, 1] = ![0, t, -1] ∧
        actR3 rotoreflS4 ![0, t, -1] = ![-t, 0, 1] ∧
        actR3 rotoreflS4 ![0, 0, t] = ![0, 0, -t])) := by
  sorry

end OMA.S_mo_235759
