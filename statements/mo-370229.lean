import Mathlib

/-!
# MMP Extremal Ray Nef Threshold and Convex Cone Structure of `Nef(X)`

Source: https://mathoverflow.net/questions/370229 (question body on running
steps of the Minimal Model Program in families `π : X → Y`).

1. Supporting divisor threshold: for any real vector space `N` (modeling
   `N¹(X)_ℝ`), linear functional `pair : N →ₗ[ℝ] ℝ` (intersection with an
   extremal curve class `R`), `K : N` with `pair K < 0` (`K`-negative ray!),
   and ample `H : N` with `0 < pair H`:
   - There exists a **unique** `t : ℝ` with `pair (K + t • H) = 0`, namely
     `t = -(pair K) / (pair H)`, and `0 < t`.
   - For all `s : ℝ`, `0 < pair (K + s • H) ↔ t < s` (and `< 0 ↔ s < t`).
2. Nef cone convexity: for any family of curve classes `NE : Set N'`, the dual
   cone `{D : N | ∀ c ∈ NE, 0 ≤ B D c}` is closed under `0`, addition, and
   nonnegative real scalar multiplication!

What is not formalized: descending fiberwise divisorial contractions or flops
to global contractions over a base `U`.

Credit: @yhay81
-/

namespace OMA.S_mo_370229

theorem main : (∀ (N : Type) [AddCommGroup N] [Module ℝ N] (pair : N →ₗ[ℝ] ℝ) (K H : N), pair K < 0 → 0 < pair H → (∃! t : ℝ, pair (K + t • H) = 0) ∧ 0 < -(pair K) / pair H ∧ ∀ s : ℝ, 0 < pair (K + s • H) ↔ -(pair K) / pair H < s) ∧ (∀ (N N' : Type) [AddCommGroup N] [Module ℝ N] (B : N →ₗ[ℝ] (N' → ℝ)) (NE : Set N'), let Nef : Set N := {D | ∀ c ∈ NE, 0 ≤ B D c}; (0 : N) ∈ Nef ∧ (∀ D₁ D₂, D₁ ∈ Nef → D₂ ∈ Nef → D₁ + D₂ ∈ Nef) ∧ (∀ (a : ℝ) (D : N), 0 ≤ a → D ∈ Nef → a • D ∈ Nef)) := by sorry

end OMA.S_mo_370229
