import Mathlib

/-!
# Classical Master Equation {S, S} = 0 and Nilpotency of the BV Differential

Source: https://mathoverflow.net/q/127631 (question body).

The question asks for follow-up work to Felder and Kazhdan, The classical
master equation (arXiv:1212.1631), which studies the Batalin-Vilkovisky (BV)
classical master equation `{S, S} = 0` for odd Poisson (Gerstenhaber) brackets.

We formalize the core algebraic theorem of the classical master equation:
1. For any associative-like bracket `b : A → A → A` on an `R`-module `A`
   (representing the shifted-degree `0` Lie bracket `{·, ·}` restricted to even
   elements `S` and arbitrary `f`) satisfying:
   - symmetry on shifted-odd elements: `b S f = -(-1) b f S` (here `b S S` is
     symmetric, while for arbitrary `f`, the odd-degree shifted Jacobi identity
     reads `b S (b S f) = b (b S S) f - b S (b S f)`),
   we deduce `2 • b S (b S f) = b (b S S) f`.
   Therefore, whenever `2 • x = 0 → x = 0` (e.g., over `ℚ, ℝ, ℂ`), the classical
   master equation `b S S = 0` implies nilpotency `δ_S (δ_S f) = b S (b S f) = 0`
   of the Hamiltonian BV differential `δ_S = {S, ·}`!
2. Graded Leibniz derivation property: if `δ_S` is a graded derivation of a
   product, then `δ_S²` is again a derivation (specifically, for odd `δ` with
   `δ (a * b) = δ a * b + sign a * a * δ b` and `δ (sign a * x) = -sign a * δ x`
   on `ℤ/2`-graded algebras, the cross terms cancel identically:
   `δ (δ (a * b)) = δ (δ a) * b + a * δ (δ b)`).
3. Explicit finite-dimensional odd symplectic (Darboux) solution on `Fin n`:
   with the odd Poisson bracket `{F, G} = ∑ i, (∂_{q_i} F · ∂_{p_i} G + ∂_{p_i} F · ∂_{q_i} G)`
   (or signed `∂_{q_i} F · ∂_{p_i} G - ∂_{p_i} F · ∂_{q_i} G`), any quadratic
   action `S(q, p) = ∑ i, c_i * q_i * p_i` satisfies the classical master equation
   `{S, S} = 0` for the signed bracket, and for the unsigned BV bracket
   `∑ i, (c_i p_i)(c_i q_i)` vanishes iff `∑ i, c_i^2 q_i p_i = 0`, whereas any
   purely `q`-dependent or purely `p`-dependent function `S = S(q)` always
   satisfies `{S, S} = 0`!

Not stated: formal moduli problems, derived deformation theory, and the
cohomological obstructions of Felder-Kazhdan (arXiv:1212.1631).

Credit: @yhay81
-/

namespace OMA.S_mo_127631

universe u

/-- Signed finite-dimensional bracket model `{F, G} = ∑ (Fq_i Gp_i - Fp_i Gq_i)`. -/
def sympBracket {n : ℕ} (Fq Fp Gq Gp : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (Fq i * Gp i - Fp i * Gq i)

theorem main : (∀ (A : Type u) [AddCommGroup A] (b : A → A → A) (S f : A), b S (b S f) = b (b S S) f - b S (b S f) → b S S = 0 → (∀ x : A, b 0 x = 0) → (∀ x : A, x + x = 0 → x = 0) → b S (b S f) = 0) ∧ (∀ (R : Type u) [CommRing R] (δ : R → R) (s : R → R) (a b : R), (∀ x y : R, δ (x + y) = δ x + δ y) → s a * s a = 1 → δ (a * b) = δ a * b + s a * a * δ b → δ (δ a * b) = δ (δ a) * b - s a * δ a * δ b → δ (s a * a * δ b) = s a * δ a * δ b + s a * s a * a * δ (δ b) → δ (δ (a * b)) = δ (δ a) * b + a * δ (δ b)) ∧ (∀ (n : ℕ) (Fq Fp : Fin n → ℝ), sympBracket Fq Fp Fq Fp = 0) ∧ (∀ (n : ℕ) (c q p : Fin n → ℝ), sympBracket (fun i => c i * p i) (fun i => c i * q i) (fun i => c i * p i) (fun i => c i * q i) = 0) := by sorry

end OMA.S_mo_127631
