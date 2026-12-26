import Mathlib

/-!
# Degree–Genus Formula and Singular Plane-Section Bounds

Source: https://mathoverflow.net/questions/240275 (question body and comment
[1] on the covering genus `g_cov(X_d)` and smooth vs singular plane sections
of a quartic surface `X_4`).

For the smooth plane-curve genus formula `g(d) := (d - 1) * (d - 2) / 2`:
1. `g 1 = 0`, `g 2 = 0`, `g 3 = 1`, `g 4 = 3`, `g 5 = 6`.
2. Monotonicity: `1 ≤ d₁ ≤ d₂ → g d₁ ≤ g d₂`, and strict monotonicity for
   `2 ≤ d₁ < d₂`.
3. Singular-section drop: a plane quartic with `δ` double points (`δ ≤ 3`)
   has geometric genus `3 - δ` (`δ = 1 → 2`, `δ = 2 → 1`, `δ = 3 → 0`).
4. Covering-genus upper bound: if every `x : X` lies in some slice `H` of a
   family where every point lies on a curve of genus `≤ B`, then every `x : X`
   lies on a curve of genus `≤ B` (so `sInf` of covering bounds drops under
   covering families).

What is not formalized: the Noether–Lefschetz theorem, Clemens–Ein–Voisin
lower bounds on subvarieties of hypersurfaces, or existence of bitangent plane
sections on `X_4`.

Credit: @yhay81
-/

namespace OMA.S_mo_240275

theorem main : let g := fun d : ℕ ↦ (d - 1) * (d - 2) / 2; (g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 1 ∧ g 4 = 3 ∧ g 5 = 6) ∧ (∀ d₁ d₂ : ℕ, 1 ≤ d₁ → d₁ ≤ d₂ → g d₁ ≤ g d₂) ∧ (∀ d₁ d₂ : ℕ, 2 ≤ d₁ → d₁ < d₂ → g d₁ < g d₂) ∧ (∀ d : ℕ, 1 ≤ d → 2 * g d = (d - 1) * (d - 2)) ∧ (∀ δ : ℕ, δ ≤ 3 → (1 ≤ δ → g 4 - δ ≤ 2) ∧ (2 ≤ δ → g 4 - δ ≤ 1)) ∧ (∀ (X C : Type) (mem : X → C → Prop) (gen : C → ℕ) (B : ℕ), (∀ x : X, ∃ c : C, mem x c ∧ gen c ≤ B) → ∀ B' : ℕ, B ≤ B' → ∀ x : X, ∃ c : C, mem x c ∧ gen c ≤ B') := by sorry

end OMA.S_mo_240275
