import Mathlib

/-!
# Formal Completion vs Rigid Analytic Generic Fiber: Unit Discs and Proper Gluing

Source: https://mathoverflow.net/q/244737 (question body and comment C1).

Let `R` be a complete rank-1 valuation ring with fraction field `K`, non-archimedean
absolute value `|·|`, and uniformizer `ϖ ∈ R` (`0 < |ϖ| < 1`). Comment C1 (Brian
Conrad) explains the canonical comparison morphism `i_X : (X̂)^{rig} ↪ (X_K)^{an}`
between the rigid analytic generic fiber of the `ϖ`-adic completion and the
analytification of the generic fiber:
- for affine space `X = 𝔸ⁿ_R` (not proper!), `i_X` is the **strict open immersion** of
  the closed unit polydisc `Dⁿ(K) = {x ∈ Kⁿ | ∀ i, |x_i| ≤ 1}` into `Kⁿ` (missing e.g.
  `(ϖ⁻¹, 0, ..., 0)`), and the Tate algebra `R⟨x⟩` consists of series `∑ a_k x^k` whose
  coefficients satisfy `a_k → 0` (converging precisely on `|x| ≤ 1`!),
- for projective space `X = ℙ¹_R` (**proper**!), the two closed unit discs
  `U₀ = {|x| ≤ 1}` and `U₁ = {|x⁻¹| ≤ 1}` cover **all** of `ℙ¹(K)` (with overlap the
  unit circle `{|x| = 1}`), making `i_X` an isomorphism!

We formalize:
1. **Closed unit polydisc `unitDisc n |·|` inside `Kⁿ`** for any non-archimedean field
   `(K, |·|)` with `ϖ ≠ 0`, `|ϖ| < 1`:
   - `unitDisc n` is closed under addition, negation, and multiplication by the valuation
     ring `R = {a : K | |a| ≤ 1}` (ultrametric property!),
   - for `n ≥ 1`, `unitDisc n` is a **strict** subset of `Kⁿ` (witnessed by `ϖ⁻¹`),
   - **Tate-algebra convergence criterion:** for any sequence `a : ℕ → K` with
     `∀ ε > 0, ∃ N, ∀ k ≥ N, |a k| < ε` (`Tendsto (|a ·|) atTop (nhds 0)`) and any
     `x ∈ K` with `|x| ≤ 1`, the terms `a k * x ^ k` tend to `0` (hence converge in any
     complete ultrametric field!).
2. **Exact proper gluing of `ℙ¹_R`:**
   - for every `x : K`, either `|x| ≤ 1` (`x ∈ U₀`) or `x ≠ 0 ∧ |x⁻¹| ≤ 1` (`x⁻¹ ∈ U₁`),
   - the overlap `U₀ ∩ U₁` is exactly the unit circle `{x : K | |x| = 1}`, which is a
     multiplicative subgroup of `Kˣ`!
3. **Exact `p`-adic instantiation (`K = ℚ_p` for any prime `p`):**
   - `p : ℚ_p` satisfies `0 < ‖(p : ℚ_p)‖ < 1`, so `p⁻¹ ∉ unitDisc 1` while `0, 1, p ∈
     unitDisc 1`, and `ℙ¹(ℚ_p)` is covered by the two closed `p`-adic unit discs.

Not formalized: Berkovich/Huber/Tate rigid-analytic spaces as locally ringed G-topological
spaces, or Conrad's Theorem 5.3.1 for general proper `R`-schemes.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_244737

/-- Closed unit `n`-polydisc in `K^n` for a normed field `K`. -/
def unitDisc (K : Type u) [NormedField K] (n : ℕ) : Set (Fin n → K) :=
  {x | ∀ i : Fin n, ‖x i‖ ≤ 1}

/-- Closed unit disc of a single coordinate. -/
def valRing (K : Type u) [NormedField K] : Set K :=
  {a | ‖a‖ ≤ 1}

/-- Overlap unit circle `{x ∈ K | ‖x‖ = 1}`. -/
def unitCircle (K : Type u) [NormedField K] : Set K :=
  {x | ‖x‖ = 1}

theorem main : ∀ (K : Type u) [NormedField K] [IsUltrametricDist K] (n : ℕ) (ϖ x y : K) (a : ℕ → K) (p : ℕ) [Fact p.Prime], (x ∈ valRing K → y ∈ valRing K → x + y ∈ valRing K ∧ -x ∈ valRing K ∧ x * y ∈ valRing K) ∧ (1 ≤ n → ϖ ≠ 0 → ‖ϖ‖ < 1 → unitDisc K n ⊂ Set.univ) ∧ (Filter.Tendsto (fun k => ‖a k‖) Filter.atTop (nhds 0) → ‖x‖ ≤ 1 → Filter.Tendsto (fun k => ‖a k * x ^ k‖) Filter.atTop (nhds 0)) ∧ (‖x‖ ≤ 1 ∨ (x ≠ 0 ∧ ‖x⁻¹‖ ≤ 1)) ∧ ((‖x‖ ≤ 1 ∧ x ≠ 0 ∧ ‖x⁻¹‖ ≤ 1) ↔ x ∈ unitCircle K) ∧ (x ∈ unitCircle K → y ∈ unitCircle K → x * y ∈ unitCircle K ∧ x⁻¹ ∈ unitCircle K) ∧ (0 < ‖(p : ℚ_[p])‖ ∧ ‖(p : ℚ_[p])‖ < 1 ∧ (fun _ : Fin 1 => ((p : ℚ_[p])⁻¹)) ∉ unitDisc ℚ_[p] 1 ∧ (fun _ : Fin 1 => (p : ℚ_[p])) ∈ unitDisc ℚ_[p] 1) := by sorry

end OMA.S_mo_244737
