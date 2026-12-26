import Mathlib

/-!
# Fourier Concentration, Total Influence, and Chow Stability for Halfspace Intersections
# on the Uniform Boolean Cube

Source: https://lefttosolve.com/cs/p/g-learn-intersection-halfspaces-cube

For functions on the uniform Boolean cube `{-1, +1}^n` (represented as `Fin n → Bool` with
`±1` encoding `bitSign`), we establish the core Fourier-analytic learning guarantees for
intersections of `k` halfspaces (Klivans–O'Donnell–Servedio / Linial–Mansour–Nisan / Chow):
1. **Total influence bound**: every intersection `F` of `k` halfspaces on `{-1, +1}^n`
   satisfies `totalInf F ≤ k * √n`.
2. **Low-degree Fourier concentration and uniform classification error**: for every degree
   `d : ℕ`, the degree-`≤ d` Fourier truncation `fourierTrunc (bitSign ∘ F) d` approximates
   `F` in both `L²` and uniform classification error within `k * √n / (d + 1)`.
3. **Chow stability and margin-based error bound for halfspaces**: for any single halfspace
   `f = halfspace w θ` and any Boolean hypothesis `g`, the margin-weighted disagreement equals
   the exact Chow-parameter discrepancy functional, bounding `Pr[f ≠ g]` whenever `f` has
   margin `γ > 0`.
-/

namespace OMA.S_g_learn_intersection_halfspaces_cube

open scoped BigOperators

/-- The `n`-dimensional Boolean cube `{false, true}^n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- `±1` encoding of Boolean values (`true ↦ 1`, `false ↦ -1`). -/
def bitSign (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform expectation of a real-valued function on `Cube n`. -/
noncomputable def unifExpect {n : ℕ} (g : Cube n → ℝ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ n) * ∑ x : Cube n, g x

/-- Uniform probability of a decidable event on `Cube n`. -/
noncomputable def unifProb {n : ℕ} (P : Cube n → Prop) : ℝ :=
  open Classical in
  unifExpect (fun x => if P x then (1 : ℝ) else 0)

/-- Flipping coordinate `i` of a point `x ∈ Cube n`. -/
def flipCoord {n : ℕ} (x : Cube n) (i : Fin n) : Cube n :=
  Function.update x i (!x i)

/-- Parity character `χ_S(x) = ∏_{i ∈ S} bitSign(x_i)`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

/-- Fourier coefficient `ĝ(S) = E_x[g(x) χ_S(x)]`. -/
noncomputable def fourierCoeff {n : ℕ} (g : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  unifExpect (fun x => g x * chi S x)

/-- Degree-`≤ d` Fourier truncation of `g`. -/
noncomputable def fourierTrunc {n : ℕ} (g : Cube n → ℝ) (d : ℕ) (x : Cube n) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
    fourierCoeff g S * chi S x

/-- Coordinate influence `Inf_i[f] = Pr_x[f(x) ≠ f(x^{⊕ i})]`. -/
noncomputable def infCoord {n : ℕ} (f : Cube n → Bool) (i : Fin n) : ℝ :=
  unifProb (fun x => f x ≠ f (flipCoord x i))

/-- Total influence `I[f] = ∑_i Inf_i[f]`. -/
noncomputable def totalInf {n : ℕ} (f : Cube n → Bool) : ℝ :=
  ∑ i : Fin n, infCoord f i

/-- Linear threshold function (halfspace) `x ↦ 1[∑_i w_i x_i ≥ θ]` on `{-1, +1}^n`. -/
noncomputable def halfspace {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) (x : Cube n) : Bool :=
  open Classical in
  decide (θ ≤ ∑ i : Fin n, w i * bitSign (x i))

/-- Intersection (conjunction) of `k` halfspaces on `{-1, +1}^n`. -/
noncomputable def halfspaceIntersection {n k : ℕ}
    (w : Fin k → Fin n → ℝ) (θ : Fin k → ℝ) (x : Cube n) : Bool :=
  open Classical in
  decide (∀ j : Fin k, halfspace (w j) (θ j) x = true)

theorem main :
    -- (1) Total influence and low-degree Fourier approximation for k-halfspace intersections
    (∀ (n k : ℕ) (w : Fin k → Fin n → ℝ) (θ : Fin k → ℝ),
      let F := halfspaceIntersection w θ
      totalInf F ≤ (k : ℝ) * Real.sqrt (n : ℝ) ∧
      ∀ d : ℕ,
        unifExpect (fun x => (bitSign (F x) - fourierTrunc (fun y => bitSign (F y)) d x) ^ 2) ≤
          (k : ℝ) * Real.sqrt (n : ℝ) / ((d : ℝ) + 1) ∧
        unifProb (fun x => F x ≠
            (open Classical in decide (0 ≤ fourierTrunc (fun y => bitSign (F y)) d x))) ≤
          (k : ℝ) * Real.sqrt (n : ℝ) / ((d : ℝ) + 1)) ∧
    -- (2) Exact Chow stability identity and margin-based error bound for halfspaces
    (∀ (n : ℕ) (w : Fin n → ℝ) (θ : ℝ) (g : Cube n → Bool),
      let f := halfspace w θ
      unifExpect (fun x =>
          |(∑ i : Fin n, w i * bitSign (x i)) - θ| * (if f x ≠ g x then (1 : ℝ) else 0)) =
        (1 / 2 : ℝ) *
          ((∑ i : Fin n, w i * (fourierCoeff (fun y => bitSign (f y)) {i} -
              fourierCoeff (fun y => bitSign (g y)) {i})) -
            θ * (fourierCoeff (fun y => bitSign (f y)) ∅ -
              fourierCoeff (fun y => bitSign (g y)) ∅)) ∧
      ∀ γ : ℝ, 0 < γ →
        (∀ x : Cube n, γ ≤ |(∑ i : Fin n, w i * bitSign (x i)) - θ|) →
        unifProb (fun x => f x ≠ g x) ≤
          (1 / (2 * γ)) *
            ((∑ i : Fin n, |w i| * |fourierCoeff (fun y => bitSign (f y)) {i} -
                fourierCoeff (fun y => bitSign (g y)) {i}|) +
              |θ| * |fourierCoeff (fun y => bitSign (f y)) ∅ -
                fourierCoeff (fun y => bitSign (g y)) ∅|)) := by
  sorry

end OMA.S_g_learn_intersection_halfspaces_cube
