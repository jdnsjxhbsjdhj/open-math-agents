import Mathlib

/-!
# Non-Minimal K3 Hypersurfaces in Weighted Projective Spaces

Source: https://mathoverflow.net/q/148886 (question body and comments C0–C3).

The Dolgachev–Kondo hypersurface
`S := (x² + y³ + z¹¹ + w⁶⁶ = 0) ⊂ ℙ(33, 22, 6, 1)`
is quasi-smooth, well-formed, and birational to a K3 surface, yet has positive canonical
amplitude `d - ∑ w_i = 4` (so `ω_S = 𝒪_S(4)`), because it contains a `(-1)`-curve passing through
cyclic quotient singularities. (Note: the question body has a small arithmetic typo writing
`66 - (33 + 22 + 11 + 1) = 4`, whereas the actual weights are `(33, 22, 6, 1)`, summing to `62`,
so `66 - 62 = 4` while `66 - (33 + 22 + 11 + 1) = -1 ≠ 4`.)

We formalize:
1. **Dolgachev–Kondo weighted hypersurface arithmetic:**
   - Weighted homogeneity: `2·33 = 3·22 = 11·6 = 66·1 = 66`.
   - Canonical amplitude `66 - (33 + 22 + 6 + 1) = 4` (and explicitly noting the OP's typo
     `66 - (33 + 22 + 11 + 1) = -1 ≠ 4`).
   - Well-formedness: the gcd of every 3 of the 4 weights `(33, 22, 6, 1)` is `1`.
   - Exact cyclic quotient singularity orders along the 3 coordinate edges on `w = 0`:
     `gcd(33, 22) = 11`, `gcd(33, 6) = 3`, `gcd(22, 6) = 2` (pairwise coprime, product `66`!).
   - Smoothness of the affine cone `x² + y³ + z¹¹ + w⁶⁶ = 0` away from `0 ∈ ℂ⁴`:
     all four partial derivatives `(2x, 3y², 11z¹⁰, 66w⁶⁵)` vanish simultaneously iff `x=y=z=w=0`.
2. **Classic well-formed amplitude-0 K3 examples (from Reid's list of 95):**
   `(4; 1,1,1,1)`, `(6; 1,1,1,3)`, `(6; 1,1,2,2)`, `(12; 1,2,3,6)`, `(42; 1,6,14,21)` all satisfy
   `amp = 0`, `w_i ∣ d`, and well-formedness (`gcd` of every 3 weights is `1`).
3. **General Fermat/Brieskorn weighted hypersurface smoothness criterion:**
   for any positive integers `e₀, e₁, e₂, e₃ ≥ 1` and `w₀, w₁, w₂, w₃ ≥ 1` with `e_i * w_i = d`,
   the affine cone `∑ z_i^{e_i} = 0` over `ℂ` has no nonzero singular points!

Not formalized: birational equivalence of `S` to a smooth K3 surface, the classification of all
95 Reid families, or the lattice-polytope generalization in comment C2.

Credit: @yhay81
-/

namespace OMA.S_mo_148886

/-- Canonical amplitude `d - (w₀ + w₁ + w₂ + w₃)` of a degree-`d` hypersurface in `ℙ(w₀,w₁,w₂,w₃)`. -/
def amp (d w₀ w₁ w₂ w₃ : ℤ) : ℤ := d - (w₀ + w₁ + w₂ + w₃)

/-- Well-formedness: every triple of the four weights has gcd `1`. -/
def WellFormed (w₀ w₁ w₂ w₃ : ℕ) : Prop :=
  Nat.gcd w₀ (Nat.gcd w₁ w₂) = 1 ∧
  Nat.gcd w₀ (Nat.gcd w₁ w₃) = 1 ∧
  Nat.gcd w₀ (Nat.gcd w₂ w₃) = 1 ∧
  Nat.gcd w₁ (Nat.gcd w₂ w₃) = 1

/-- Every weight divides `d` (Brieskorn/Fermat condition). -/
def AllDiv (d w₀ w₁ w₂ w₃ : ℕ) : Prop :=
  w₀ ∣ d ∧ w₁ ∣ d ∧ w₂ ∣ d ∧ w₃ ∣ d

theorem main : ∀ (x y z w : ℂ) (e : Fin 4 → ℕ) (v : Fin 4 → ℂ), (2 * 33 = 66 ∧ 3 * 22 = 66 ∧ 11 * 6 = 66 ∧ 66 * 1 = 66) ∧ (amp 66 33 22 6 1 = 4 ∧ amp 66 33 22 11 1 = -1) ∧ WellFormed 33 22 6 1 ∧ (Nat.gcd 33 22 = 11 ∧ Nat.gcd 33 6 = 3 ∧ Nat.gcd 22 6 = 2 ∧ 11 * 3 * 2 = 66) ∧ ((2 * x = 0 ∧ 3 * y ^ 2 = 0 ∧ 11 * z ^ 10 = 0 ∧ 66 * w ^ 65 = 0) ↔ (x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0)) ∧ (WellFormed 1 1 1 1 ∧ amp 4 1 1 1 1 = 0 ∧ AllDiv 4 1 1 1 1) ∧ (WellFormed 1 1 1 3 ∧ amp 6 1 1 1 3 = 0 ∧ AllDiv 6 1 1 1 3) ∧ (WellFormed 1 1 2 2 ∧ amp 6 1 1 2 2 = 0 ∧ AllDiv 6 1 1 2 2) ∧ (WellFormed 1 2 3 6 ∧ amp 12 1 2 3 6 = 0 ∧ AllDiv 12 1 2 3 6) ∧ (WellFormed 1 6 14 21 ∧ amp 42 1 6 14 21 = 0 ∧ AllDiv 42 1 6 14 21) ∧ ((∀ i : Fin 4, 2 ≤ e i) → ((∀ i : Fin 4, (e i : ℂ) * v i ^ (e i - 1) = 0) ↔ (∀ i : Fin 4, v i = 0))) := by sorry

end OMA.S_mo_148886
