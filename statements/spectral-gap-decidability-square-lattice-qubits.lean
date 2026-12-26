import Mathlib

/-!
# Spectral-gap decidability for square-lattice qubits

Source: https://arxiv.org/abs/1502.04135
(Toby S. Cubitt, David Pérez-García, and Michael M. Wolf, Undecidability of the spectral gap,
Nature 528 (2015), 207-211; open question for local dimension `d = 2`, qubits)
Credit: @TurtlesMaster1

Consider translation-invariant nearest-neighbor qubit Hamiltonians on an `L × L` square lattice
with open boundary conditions, specified by Hermitian matrices `h₀` on `ℂ²` and `h_x, h_y` on
`ℂ² ⊗ ℂ²` with algebraic matrix entries given exactly:
`H_L = ∑_u h_0^{(u)} + ∑_{(u,v) horiz} h_x^{(u,v)} + ∑_{(u,v) vert} h_y^{(u,v)}`
acting on `(ℂ²)^{⊗ L²}`, with horizontal pairs ordered left to right and vertical pairs ordered
bottom to top.

Exact algebraic complex numbers are encoded as isolating-disk descriptions `(cs, rx, ry, r)`
(a nonzero integer polynomial `cs` together with a rational center `(rx, ry)` and positive
rational radius `r` isolating a unique complex root `z`). An input `(h₀, h_x, h_y)` is encoded
as a 36-element list of such codes (`4 + 16 + 16`), which carries Mathlib's `Primcodable`
structure.

Promise problem:
- **Gapped**: `∃ γ > 0, L₀` such that for all `L ≥ L₀` (`L ≥ 1`), the ground state of `H_L` at
  its least eigenvalue `E₀(L)` is unique (1-dimensional eigenspace) and every other eigenvalue
  of `H_L` is at least `E₀(L) + γ`.
- **Gapless**: `∃ c > 0` such that for every `ε > 0`, `∃ L₀` such that for all `L ≥ L₀`
  (`L ≥ 1`), every `r ∈ [E₀(L), E₀(L) + c]` lies within `ε` of some eigenvalue of `H_L`.

The open problem asks whether there exists a partial computable (`Partrec`) algorithm that halts
on every promised input `(h₀, h_x, h_y)` and outputs `true` for gapped inputs and `false` for
gapless inputs.
-/

namespace OMA.S_spectral_gap_decidability_square_lattice_qubits

open BigOperators

/-- Rational number encoded as `(num, den)` representing `num / (den + 1)`. -/
abbrev RatCode := ℤ × ℕ

/-- Exact isolating-disk code for an algebraic complex number: integer polynomial coefficients
`cs`, rational center `(rx, ry)`, and rational radius `rr`. -/
abbrev AlgCode := List ℤ × RatCode × RatCode × RatCode

/-- Encoded input `(h₀, h_x, h_y)` as a list of 36 algebraic number codes (`4 + 16 + 16`). -/
abbrev InputCode := List AlgCode

/-- Real value of a `RatCode`. -/
noncomputable def ratVal (q : RatCode) : ℝ :=
  (q.1 : ℝ) / ((q.2 + 1 : ℕ) : ℝ)

/-- Evaluate an integer polynomial given by its coefficient list `[c₀, c₁, ...]` at `z ∈ ℂ`. -/
def evalIntPoly : List ℤ → ℂ → ℂ
  | [], _ => 0
  | c :: cs, z => (c : ℂ) + z * evalIntPoly cs z

/-- `code : AlgCode` is a valid isolating-disk encoding of the algebraic complex number `z`. -/
def EncodesAlg (code : AlgCode) (z : ℂ) : Prop :=
  let (cs, rx, ry, rr) := code
  let ctr : ℂ := (ratVal rx : ℂ) + (ratVal ry : ℂ) * Complex.I
  (∃ c ∈ cs, c ≠ 0) ∧
  0 < ratVal rr ∧
  evalIntPoly cs z = 0 ∧
  ‖z - ctr‖ < ratVal rr ∧
  ∀ w : ℂ, evalIntPoly cs w = 0 → ‖w - ctr‖ < ratVal rr → w = z

/-- `code : InputCode` encodes the Hermitian triple `(h₀, h_x, h_y)`. -/
def EncodesInput (code : InputCode)
    (h0 : Matrix (Fin 2) (Fin 2) ℂ)
    (hx hy : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  h0.IsHermitian ∧ hx.IsHermitian ∧ hy.IsHermitian ∧
  code.length = 36 ∧
  (∀ i j : Fin 2, ∃ ac, code[2 * i.val + j.val]? = some ac ∧ EncodesAlg ac (h0 i j)) ∧
  (∀ p q : Fin 2 × Fin 2,
    ∃ ac, code[4 + 4 * (2 * p.1.val + p.2.val) + (2 * q.1.val + q.2.val)]? = some ac ∧
      EncodesAlg ac (hx p q)) ∧
  (∀ p q : Fin 2 × Fin 2,
    ∃ ac, code[20 + 4 * (2 * p.1.val + p.2.val) + (2 * q.1.val + q.2.val)]? = some ac ∧
      EncodesAlg ac (hy p q))

/-- Computational basis configurations of `L × L` qubits. -/
abbrev Config (L : ℕ) := (Fin L × Fin L) → Fin 2

/-- On-site interaction term `h₀` acting on site `u`. -/
def siteTerm (L : ℕ) (h0 : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin L × Fin L)
    (c c' : Config L) : ℂ :=
  if ∀ w : Fin L × Fin L, w ≠ u → c w = c' w then h0 (c u) (c' u) else 0

/-- Nearest-neighbor two-qubit interaction term `h` acting on the ordered pair `(u, v)`. -/
def pairTerm (L : ℕ) (h : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (u v : Fin L × Fin L) (c c' : Config L) : ℂ :=
  if ∀ w : Fin L × Fin L, w ≠ u → w ≠ v → c w = c' w then
    h (c u, c v) (c' u, c' v)
  else 0

/-- The `L × L` square-lattice qubit Hamiltonian `H_L` with open boundary conditions. -/
def ham (L : ℕ) (h0 : Matrix (Fin 2) (Fin 2) ℂ)
    (hx hy : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Config L) (Config L) ℂ :=
  fun c c' =>
    (∑ u : Fin L × Fin L, siteTerm L h0 u c c') +
    (∑ x : Fin (L - 1), ∑ y : Fin L,
      pairTerm L hx
        (⟨x.val, by have := x.isLt; omega⟩, y)
        (⟨x.val + 1, by have := x.isLt; omega⟩, y) c c') +
    (∑ x : Fin L, ∑ y : Fin (L - 1),
      pairTerm L hy
        (x, ⟨y.val, by have := y.isLt; omega⟩)
        (x, ⟨y.val + 1, by have := y.isLt; omega⟩) c c')

/-- Real eigenvalue spectrum of `H_L`. -/
def eigValSet (L : ℕ) (h0 : Matrix (Fin 2) (Fin 2) ℂ)
    (hx hy : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Set ℝ :=
  {lam : ℝ | ∃ v : Config L → ℂ, v ≠ 0 ∧ (ham L h0 hx hy).mulVec v = (lam : ℂ) • v}

/-- Ground-state energy `E₀(L)` (least eigenvalue of `H_L`). -/
noncomputable def groundEnergy (L : ℕ) (h0 : Matrix (Fin 2) (Fin 2) ℂ)
    (hx hy : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  sInf (eigValSet L h0 hx hy)

/-- Gapped promise: unique ground state and uniform spectral gap `γ > 0` for all large `L`. -/
def IsGapped (h0 : Matrix (Fin 2) (Fin 2) ℂ)
    (hx hy : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ (γ : ℝ) (L0 : ℕ), 0 < γ ∧
    ∀ L : ℕ, L0 ≤ L → 1 ≤ L →
      let E0 := groundEnergy L h0 hx hy
      (∃ v0 : Config L → ℂ, v0 ≠ 0 ∧
        (ham L h0 hx hy).mulVec v0 = (E0 : ℂ) • v0 ∧
        ∀ v : Config L → ℂ, (ham L h0 hx hy).mulVec v = (E0 : ℂ) • v →
          ∃ a : ℂ, v = a • v0) ∧
      (∀ lam ∈ eigValSet L h0 hx hy, lam = E0 ∨ E0 + γ ≤ lam)

/-- Gapless promise: spectrum becomes dense in `[E₀(L), E₀(L) + c]` as `L → ∞`. -/
def IsGapless (h0 : Matrix (Fin 2) (Fin 2) ℂ)
    (hx hy : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ,
      ∀ L : ℕ, L0 ≤ L → 1 ≤ L →
        let E0 := groundEnergy L h0 hx hy
        ∀ r : ℝ, E0 ≤ r → r ≤ E0 + c →
          ∃ lam ∈ eigValSet L h0 hx hy, |r - lam| ≤ ε

/-- Spectral-gap decidability problem for square-lattice qubits: does there exist a partial
computable algorithm halting on every promised `(h₀, h_x, h_y)` and correctly deciding whether
`H_L` is gapped (`true`) or gapless (`false`)? -/
theorem main :
    ∃ f : InputCode →. Bool,
      Partrec f ∧
      ∀ (code : InputCode) (h0 : Matrix (Fin 2) (Fin 2) ℂ)
        (hx hy : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        EncodesInput code h0 hx hy →
        (IsGapped h0 hx hy ∧ ¬ IsGapless h0 hx hy → f code = Part.some true) ∧
        (IsGapless h0 hx hy ∧ ¬ IsGapped h0 hx hy → f code = Part.some false) := by
  sorry

end OMA.S_spectral_gap_decidability_square_lattice_qubits
