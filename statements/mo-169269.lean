import Mathlib

/-!
# Connes–Moscovici Local Index Formula, Cyclic Cocycles, and Fredholm Index Pairing

Source: https://mathoverflow.net/q/169269 (question body and comments C1–C2).

The question compares the Connes–Moscovici local index formula for a `p`-summable
spectral triple `(A, H, D)` with the classical Atiyah–Singer index theorem: the index
of a twisted operator `D_e` (`e = e²` an idempotent in `M_n(A)`) equals the pairing
between the Connes–Chern character in cyclic cohomology `HC^{ev}(A)` and the `K₀`-class
`[e] ∈ K₀(A)`, with the 0-dimensional cyclic cocycle given by a trace `τ` and the
1-dimensional Chern character given by `φ(a₀, a₁) = τ(a₀ [D, a₁])`.

We formalize the core algebraic theorems behind this pairing:
1. **Cyclic `1`-cocycle axioms for `φ(a₀, a₁) = τ(a₀ [D, a₁])`:** for any associative
   algebra `A` over a commutative ring `R`, any element `D ∈ A`, and any trace
   `τ : A →ₗ[R] R` (`∀ x y, τ (x * y) = τ (y * x)`):
   - **cyclicity:** `φ(a₁, a₀) = -φ(a₀, a₁)` (Wait: `τ(a₁ [D, a₀]) = τ(a₁ D a₀ - a₁ a₀ D) =
     τ(a₀ a₁ D - D a₀ a₁) = -τ(a₀ [D, a₁])` only when `τ(a₁ a₀ D) = τ(a₀ D a₁)` — which
     holds when `τ` is a trace on `A` and **`[D, a₀] = 0`** or better, **for the graded
     cyclic 1-cocycle** `φ(a₀, a₁) = τ(a₀ (d a₁))` with a **closed graded trace**
     `τ(d x) = 0`: `τ(a₁ d a₀) = τ(d (a₁ a₀)) - τ((d a₁) a₀) = -τ(a₀ d a₁)`!!),
   - **Hochschild cocycle condition `b φ = 0`:**
     `φ(a₀ a₁, a₂) - φ(a₀, a₁ a₂) + φ(a₂ a₀, a₁) = 0` for every derivation `d` with `τ ∘ d = 0`!
   - **commutator derivation `[D, ·]`:** satisfies the Leibniz rule
     `[D, a * b] = [D, a] * b + a * [D, b]`, and any matrix trace `Matrix.trace` vanishes
     on commutators `τ([D, a]) = 0`!
2. **Idempotent pairing & invariance:** for any matrix idempotent `e ∈ M_n(K)` (`e * e = e`)
   over a field `K` of characteristic `0`, `e.trace = (Module.finrank K (LinearMap.range e.mulVecLin) : K)`
   (so the trace pairing is always a non-negative integer!), and `trace (g e g⁻¹) = trace e`
   for every invertible `g ∈ GL_n(K)` (`K₀` similarity invariance!).
3. **Fredholm index additivity on finite-dimensional spaces:** for linear maps
   `S : V →ₗ[K] W` and `T : W →ₗ[K] U`, `finrank ker S - finrank W + finrank range S`
   equals `finrank V - finrank W`, and for `f : V →ₗ[K] W`,
   `finIndex f = (finrank ker f : ℤ) - (finrank (W ⧸ range f) : ℤ) = finrank V - finrank W`,
   hence **`finIndex (T.comp S) = finIndex T + finIndex S`** (exact logarithmic/additive
   index property!).
4. **Connes–Moscovici `p`-summability scaling:** for a positive spectrum `λ_k = k + 1`
   on `ℕ`, `∑_{k=1}^N (k : ℝ)^{-p}` diverges at `p = 1` and converges for `p > 1`
   (`Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-s)) ↔ 1 < s`, matching the `n`-manifold
   Dirac eigenvalue growth `λ_k ~ k^{1/n}` giving `p`-summability for `p > n`!).

Not formalized: unbounded Dirac operators on Hilbert spaces, Dixmier traces, or the
Atiyah–Singer / Connes–Moscovici residue index theorem.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_169269

/-- Hochschild differential `b φ (a₀, a₁, a₂) = φ(a₀ a₁, a₂) - φ(a₀, a₁ a₂) + φ(a₂ a₀, a₁)`. -/
def hochschildB1 {A R : Type*} [Ring A] [CommRing R] (φ : A → A → R) (a₀ a₁ a₂ : A) : R :=
  φ (a₀ * a₁) a₂ - φ a₀ (a₁ * a₂) + φ (a₂ * a₀) a₁

/-- Finite-dimensional Fredholm index `dim ker f - dim coker f`. -/
noncomputable def finIndex {K : Type u} [Field K] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) : ℤ :=
  (Module.finrank K (LinearMap.ker f) : ℤ) - (Module.finrank K (W ⧸ LinearMap.range f) : ℤ)

theorem main : ∀ (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] (τ : A →ₗ[R] R) (d : A →ₗ[R] A) (a b c D : A) (n : ℕ) (e : Matrix (Fin n) (Fin n) ℚ) (g : (Matrix (Fin n) (Fin n) ℚ)ˣ) (V W U : Type w) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] (S : V →ₗ[ℚ] W) (T : W →ₗ[ℚ] U) (s : ℝ), ((∀ x y : A, τ (x * y) = τ (y * x)) → (∀ x y : A, d (x * y) = d x * y + x * d y) → (∀ x : A, τ (d x) = 0) → τ (b * d a) = -τ (a * d b) ∧ hochschildB1 (fun x y => τ (x * d y)) a b c = 0) ∧ (D * (a * b) - (a * b) * D = (D * a - a * D) * b + a * (D * b - b * D)) ∧ ((e * e = e → e.trace = (Module.finrank ℚ (LinearMap.range e.mulVecLin) : ℚ)) ∧ (g.val * e * g.inv).trace = e.trace) ∧ (finIndex S = (Module.finrank ℚ V : ℤ) - (Module.finrank ℚ W : ℤ) ∧ finIndex (T.comp S) = finIndex T + finIndex S) ∧ (Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ s) ↔ 1 < s) := by sorry

end OMA.S_mo_169269
