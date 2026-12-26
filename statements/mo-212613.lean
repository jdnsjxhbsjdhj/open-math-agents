import Mathlib

/-!
# Coherent Cohomology, Arithmetic Genus, and Stable Range of `M̄_g`

Source: https://mathoverflow.net/questions/212613 (question body asking whether
`H^i(M̄_g, O_{M̄_g}) ≠ 0` for some `i > 0` and `g`, noting the stable range
`i < (g - 1) / 2` and the arithmetic genus test `χ_a(M̄_g) ≠ 1`).

1. Arithmetic genus test: for any dimension `d : ℕ` and Betti/Hodge tuple
   `h : ℕ → ℤ` with `h 0 = 1`, define
   `χ_a := ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * h i`.
   - If `h i = 0` for all `1 ≤ i ≤ d`, then `χ_a = 1`.
   - Contrapositively, `χ_a ≠ 1` implies `∃ i, 1 ≤ i ∧ i ≤ d ∧ h i ≠ 0`!
2. Hodge-symmetry vanishing in the stable range: if `h^{p,q} = h^{q,p}` and
   all classes in degree `i < (g - 1) / 2` are purely `(p, p)` (i.e.
   `p + q = i → p ≠ q → h^{p,q} = 0`), then `h^{0,i} = 0` for every
   `0 < i < (g - 1) / 2`.
3. Stable-range dimension arithmetic for `M̄_g` (`dim_ℂ M̄_g = 3g - 3`):
   the positive stable range `{i : ℕ | 0 < i ∧ 2 * i < g - 1}` is nonempty iff
   `g ≥ 4`, and for every `i` with `2 * i < g - 1` (`g ≥ 2`), `6 * i < 3 * g - 3`
   (covering less than `1/6` of `dim_ℂ M̄_g`).

What is not formalized: computing `H^i(M̄_g, O_{M̄_g})` or `χ_a(M̄_g)` for
specific genera `g ≥ 24`.

Credit: @yhay81
-/

namespace OMA.S_mo_212613

theorem main : (∀ (d : ℕ) (h : ℕ → ℤ), h 0 = 1 → (∀ i : ℕ, 1 ≤ i → i ≤ d → h i = 0) → ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * h i = 1) ∧ (∀ (d : ℕ) (h : ℕ → ℤ), h 0 = 1 → (∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * h i ≠ 1) → ∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ h i ≠ 0) ∧ (∀ (g : ℕ) (h : ℕ → ℕ → ℤ), (∀ p q : ℕ, h p q = h q p) → (∀ p q : ℕ, 2 * (p + q) < g - 1 → p ≠ q → h p q = 0) → ∀ i : ℕ, 0 < i → 2 * i < g - 1 → h 0 i = 0 ∧ h i 0 = 0) ∧ (∀ g : ℕ, (∃ i : ℕ, 0 < i ∧ 2 * i < g - 1) ↔ 4 ≤ g) ∧ (∀ g i : ℕ, 2 ≤ g → 2 * i < g - 1 → 6 * i < 3 * g - 3) := by sorry

end OMA.S_mo_212613
