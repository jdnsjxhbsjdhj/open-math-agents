import Mathlib

/-!
# Fuchsian Regular Singular Linear Systems, Residues, and Gauge Transforms

Source: https://mathoverflow.net/questions/442775 (question body on Fuchsian
systems `dI/dz = (∑ A_{I,a} / (z - z_{I,a})) I` and apparent singularities vs
non-Fuchsian regular singular points).

This statement formalizes three exact analytic/algebraic facts:
1. **Euler/Fuchsian power solutions:** for any `z₀ : ℂ`, `n : ℕ` (`1 ≤ n`),
   finite-dimensional `ℂ`-normed space `V`, operator `A : V →ₗ[ℂ] V`, and
   eigenvector `v : V` with `A v = (n : ℂ) • v`, the vector function
   `I(z) = (z - z₀) ^ n • v` satisfies `HasDerivAt I ((z - z₀)⁻¹ • A (I z)) z`
   for every `z ≠ z₀`.
2. **Partial-fraction residue recovery:** for any finite set `S : Finset ι`,
   distinct poles `p : ι → ℂ`, residue operators `A : ι → V →ₗ[ℂ] V`, and
   `j ∈ S`, the Fuchsian connection matrix `M(z) = ∑ i ∈ S, (z - p i)⁻¹ • A i`
   satisfies `(z - p j) • M z = A j + ∑ i ∈ S.erase j, ((z - p j) / (z - p i)) • A i`
   for all `z ≠ p j`, and `M` has residue `A j` at `p j`
   (`Filter.Tendsto (fun z ↦ (z - p j) • M z) (nhdsWithin (p j) {p j}ᶜ) (nhds (A j))`
   in the scalar case `V = ℂ`).
3. **Gauge transformation law (apparent singularities):** for scalar functions
   `P, J, P', J', M : ℂ → ℂ` and `z : ℂ`, if `HasDerivAt P (P' z) z`,
   `HasDerivAt J (J' z) z`, `P z ≠ 0`, and `(P * J)' = M * (P * J)` (i.e.
   `P' z * J z + P z * J' z = M z * (P z * J z)`), then
   `J' z = (M z - P' z / P z) * J z` — in particular, for `P(z) = (z - z₀)^k`,
   multiplying a regular solution `J` by `P` shifts the connection by the
   simple pole `k / (z - z₀)` (an apparent singularity).

What is not formalized: hypergeometric Euler integrals `J(z)`, flat vector
bundles over `ℂℙ¹`, or the Riemann–Hilbert problem (Bolibrukh's counterexample).

Credit: @yhay81
-/

namespace OMA.S_mo_442775

theorem main : (∀ (z₀ : ℂ) (n : ℕ), 1 ≤ n → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (A : V →ₗ[ℂ] V) (v : V), A v = (n : ℂ) • v → ∀ z : ℂ, z ≠ z₀ → HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ n • v) ((z - z₀)⁻¹ • A ((z - z₀) ^ n • v)) z) ∧ (∀ (ι : Type) [DecidableEq ι] (S : Finset ι) (p a : ι → ℂ) (j : ι), j ∈ S → (∀ i ∈ S, i ≠ j → p i ≠ p j) → (∀ z : ℂ, z ≠ p j → (z - p j) * (∑ i ∈ S, a i / (z - p i)) = a j + ∑ i ∈ S.erase j, ((z - p j) / (z - p i)) * a i) ∧ Filter.Tendsto (fun z : ℂ ↦ (z - p j) * (∑ i ∈ S, a i / (z - p i))) (nhdsWithin (p j) {p j}ᶜ) (nhds (a j))) ∧ (∀ (P J : ℂ → ℂ) (P' J' M z : ℂ), HasDerivAt P P' z → HasDerivAt J J' z → P z ≠ 0 → P' * J z + P z * J' = M * (P z * J z) → HasDerivAt (fun w ↦ P w * J w) (M * (P z * J z)) z ∧ J' = (M - P' / P z) * J z) := by sorry

end OMA.S_mo_442775
