import Mathlib

namespace OMA.S_mo_391414

/-!
# Lefschetz pencil slit retraction, radial retraction, Euler characteristic, and Picard-Lefschetz twist

Source: https://mathoverflow.net/q/391414 (question body recalls Lefschetz's slit configuration
R = union_{i=0}^N [y_0, y_i] in P^1 = C union {infty} for a Lefschetz fibration of complex
surfaces; comment [C1] notes that P^1 \ {infty} retracts onto R).

Formalized here are the exact topological and symplectic-algebraic ingredients:
(1) exact strong deformation retraction of any slit star R = {z | exists i, exists s in [0, 1],
    z = (1 - s) y_0 + s y_i} onto its basepoint y_0 via H(t, z) = (1 - t) z + t y_0 (mapping
    [0, 1] x R into R, fixing y_0, and contracting R to y_0 at t = 1);
(2) exact radial deformation retraction of the punctured complex plane C \ {0} onto S^1 via
    r(z) = z / ||z|| (continuous, ||r(z)|| = 1, identity on S^1, straight-line homotopy to id);
(3) exact Picard-Lefschetz Dehn-twist symplectic transvection T_delta(x) = x + omega(x, delta) * delta:
    fixes delta, preserves the skew-symmetric intersection form omega, and has explicit inverse
    T_delta^{-1}(x) = x - omega(x, delta) * delta;
(4) exact Lefschetz fibration Euler characteristic formula chi(S) = 2(2 - 2g) + N (verifying
    rational elliptic surface g = 1, N = 12 -> chi = 12 and elliptic K3-type g = 1, N = 24 -> chi = 24).

Not formalized: lifting the base deformation retraction of C \ {infty} onto R to the total
space of a Lefschetz fibration (Lamotke 1981).

Credit: @yhay81
-/

def plTwist {V : Type} [AddCommGroup V] [Module ℝ V] (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (δ x : V) : V :=
  x + ω x δ • δ

theorem main : (∀ (N : ℕ) (y0 : ℂ) (y : Fin N → ℂ), let R : Set ℂ := {z : ℂ | z = y0 ∨ ∃ (i : Fin N) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ z = ((1 - s : ℝ) : ℂ) * y0 + (s : ℂ) * y i}; let H : ℝ × ℂ → ℂ := fun p => ((1 - p.1 : ℝ) : ℂ) * p.2 + (p.1 : ℂ) * y0; Continuous H ∧ (∀ z ∈ R, H (0, z) = z ∧ H (1, z) = y0) ∧ (∀ t : ℝ, H (t, y0) = y0) ∧ (∀ (t : ℝ) (z : ℂ), 0 ≤ t → t ≤ 1 → z ∈ R → H (t, z) ∈ R)) ∧ (∀ (z : ℂ), z ≠ 0 → let r := z / (‖z‖ : ℂ); ‖r‖ = 1 ∧ (‖z‖ = 1 → r = z) ∧ ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * r ≠ 0) ∧ (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (δ : V), (∀ x y : V, ω y x = -ω x y) → plTwist ω δ δ = δ ∧ (∀ x y : V, ω (plTwist ω δ x) (plTwist ω δ y) = ω x y) ∧ (∀ x : V, plTwist ω δ (x - ω x δ • δ) = x)) ∧ (let χ := fun (g N : ℤ) => 2 * (2 - 2 * g) + N; χ 1 12 = 12 ∧ χ 1 24 = 24 ∧ ∀ (g N : ℤ), χ g (N + 1) = χ g N + 1) := by sorry

end OMA.S_mo_391414
