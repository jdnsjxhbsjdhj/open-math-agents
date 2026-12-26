import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Okada-Schur functions and the Martin boundary of the Young-Fibonacci lattice

Source: https://mathoverflow.net/questions/384280

Elements of the Young-Fibonacci lattice `𝕐𝔽` are finite words in the alphabet `{1, 2}`, graded by
digit-sum length `|u|`. For an infinite real sequence `y = (y_1, y_2, y_3, ...)` (indexed from `0`
so `y i` denotes `y_{i + 1}`), the associated Okada-Schur function `σ_y : 𝕐𝔽 → ℝ` is defined
recursively by `σ_y(1^k) = T_k(y)` and `σ_y(1^k 2 v) = S_k(y + |v|) · σ_y(v)`, where `T_ℓ(y)` and
`S_{ℓ - 1}(y)` are the `ℓ × ℓ` tridiagonal determinants introduced by Okada and `y + r` is the
shifted sequence `i ↦ y (i + r)`. In particular, `y = (1/2, 1/3, 1/4, ...)` yields the Plancherel
state `φ_P(u) = dim(∅, u) / |u|!`.

The Martin boundary `E` of `𝕐𝔽` consists of the pointwise limits of the Martin kernel
`K(u, v) = dim(u, v) / dim(∅, v)` along sequences `v_n ∈ 𝕐𝔽` with `|v_n| → ∞`, where `dim(u, v)` is
the number of saturated chains from `u` to `v` in `𝕐𝔽`. Question 1 asks for which sequences `y` with
strictly positive `σ_y` one has `σ_y ∈ E`, conjecturing that this happens if and only if
`y = (1/2, 1/3, 1/4, ...)`.
-/

namespace OMA.S_mo_384280

/-- Alphabet `{1, 2}` of Fibonacci words. -/
inductive Digit : Type
  | one : Digit
  | two : Digit

/-- Finite Fibonacci words (elements of the Young-Fibonacci lattice `𝕐𝔽`), written left to right so
that `1^k 2 v` is `List.replicate k Digit.one ++ Digit.two :: v`. -/
abbrev FibWord : Type := List Digit

/-- The length (rank) `|u|` of a Fibonacci word `u`, equal to the sum of its digits. -/
def wordLen : FibWord → ℕ
  | [] => 0
  | Digit.one :: u => 1 + wordLen u
  | Digit.two :: u => 2 + wordLen u

/-- Covering relation `u ⋖ w` of the Young-Fibonacci lattice `𝕐𝔽`: scanning from left to right past
leading `2`s, either insert a `1` before any number of those leading `2`s, or change the leftmost
`1` (when present) into a `2`. -/
inductive Covers : FibWord → FibWord → Prop
  | prepend_one (u : FibWord) : Covers u (Digit.one :: u)
  | one_to_two (u : FibWord) : Covers (Digit.one :: u) (Digit.two :: u)
  | two_step {u w : FibWord} : Covers u w → Covers (Digit.two :: u) (Digit.two :: w)

/-- Saturated chain `u = u_0 ⋖ u_1 ⋖ ... ⋖ u_n = v` in `𝕐𝔽`, recorded by `[u_1, ..., u_n]`. -/
def IsSatChain : FibWord → FibWord → List FibWord → Prop
  | u, v, [] => u = v
  | u, v, w :: rest => Covers u w ∧ IsSatChain w v rest

/-- Number `dim(u, v)` of saturated chains from `u` to `v` in `𝕐𝔽`. -/
noncomputable def chainCount (u v : FibWord) : ℕ :=
  Set.ncard {c : List FibWord | IsSatChain u v c}

/-- Martin kernel `K(u, v) = dim(u, v) / dim(∅, v)` of the Young-Fibonacci lattice. -/
noncomputable def martinKernel (u v : FibWord) : ℝ :=
  (chainCount u v : ℝ) / (chainCount [] v : ℝ)

/-- The Martin boundary `E` of the Young-Fibonacci lattice `𝕐𝔽`, consisting of functions
`φ : 𝕐𝔽 → ℝ` arising as pointwise limits `φ(u) = lim_{n → ∞} K(u, v_n)` along sequences in `𝕐𝔽`
with `|v_n| → ∞`. -/
def martinBoundary : Set (FibWord → ℝ) :=
  {φ | ∃ v : ℕ → FibWord,
    Filter.Tendsto (fun n => wordLen (v n)) Filter.atTop Filter.atTop ∧
    ∀ u : FibWord, Filter.Tendsto (fun n => martinKernel u (v n)) Filter.atTop (nhds (φ u))}

/-- Shift `y + r` of a sequence `y : ℕ → ℝ` by `r ≥ 0`. -/
def shiftSeq (y : ℕ → ℝ) (r : ℕ) : ℕ → ℝ :=
  fun i => y (i + r)

/-- The `ℓ × ℓ` tridiagonal matrix defining `T_ℓ(y)`, with `1`s on the main diagonal and
subdiagonal and `y_1, ..., y_{ℓ - 1}` (here `y 0, ..., y (ℓ - 2)`) on the superdiagonal. -/
def matT (y : ℕ → ℝ) (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then 1
    else if i.1 + 1 = j.1 then y i.1
    else if j.1 + 1 = i.1 then 1
    else 0

/-- The `(k + 1) × (k + 1)` tridiagonal matrix defining `S_k(y)` (i.e. `S_{ℓ - 1}(y)` for
`ℓ = k + 1`), with `(y_1, 1, ..., 1)` on the main diagonal, `1`s on the subdiagonal, and
`y_2, ..., y_{k + 1}` (here `y 1, ..., y k`) on the superdiagonal. -/
def matS (y : ℕ → ℝ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    if i.1 = 0 ∧ j.1 = 0 then y 0
    else if i.1 = j.1 then 1
    else if i.1 + 1 = j.1 then y (i.1 + 1)
    else if j.1 + 1 = i.1 then 1
    else 0

/-- Auxiliary structural recursion accumulating `k` leading `1`s: gives `det (matT y k)` on `1^k`
and `det (matS (y + |v|) k) · σ_y(v)` on `1^k 2 v`. -/
noncomputable def okadaSchurAux (y : ℕ → ℝ) : ℕ → FibWord → ℝ
  | k, [] => (matT y k).det
  | k, Digit.one :: u => okadaSchurAux y (k + 1) u
  | k, Digit.two :: v => (matS (shiftSeq y (wordLen v)) k).det * okadaSchurAux y 0 v

/-- The Okada-Schur function `σ_y : 𝕐𝔽 → ℝ` associated to the real sequence `y`. -/
noncomputable def okadaSchur (y : ℕ → ℝ) (u : FibWord) : ℝ :=
  okadaSchurAux y 0 u

/-- For any real sequence `y = (y_1, y_2, y_3, ...)` whose Okada-Schur function `σ_y` is strictly
positive on `𝕐𝔽`, `σ_y` belongs to the Martin boundary `E` of `𝕐𝔽` if and only if
`y = (1/2, 1/3, 1/4, ...)` (the Plancherel sequence `y i = 1 / (i + 2)`). -/
theorem main :
    ∀ y : ℕ → ℝ,
      (∀ u : FibWord, 0 < okadaSchur y u) →
      (okadaSchur y ∈ martinBoundary ↔ ∀ i : ℕ, y i = 1 / ((i : ℝ) + 2)) := by
  sorry

end OMA.S_mo_384280
