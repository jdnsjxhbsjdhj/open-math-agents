import Mathlib

/-!
# Quantization of a Courant algebroid over a point: the cubic Clifford element

Source: https://mathoverflow.net/questions/263492

A Courant algebroid over a point is a quadratic Lie algebra (g, metric). As a symplectic Lie
2-algebroid it is the odd symplectic space g[1] with the cubic Hamiltonian
Theta = (1/6) f_abc xi^a xi^b xi^c, and the classical master equation {Theta, Theta} = 0 is
the Jacobi identity. Quantizing the odd Poisson bracket {xi^a, xi^b} = delta^ab gives the Clifford
relations g_a g_b + g_b g_a = 2 delta_ab, and the quantization of Theta is the cubic element
D = sum f_abc g_a g_b g_c (Kostant cubic Dirac operator, Alekseev-Meinrenken quantum Weil algebra).

In any ring A over Q containing elements g_a satisfying the Clifford relations, with f totally
antisymmetric (structure constants in an orthonormal basis of an invariant metric) and satisfying
the Jacobi identity, theorem main proves:
1. the anticommutator of D with g_d is 6 F_d, where F_d = sum f_dbc g_b g_c is the quantized
   moment (the quantized Hamiltonian vector field of Theta on the generator xi^d);
2. the derived bracket of generators: F_x g_y - g_y F_x = -4 sum_b f_xyb g_b, i.e. the
   quantum derived bracket [[D, g_x], g_y] reproduces the Lie bracket, which is the Courant
   (Dorfman) bracket of the Courant algebroid over a point; this is the semiclassical data;
3. F_x commutes with D;
4. the quantum master equation: D^2 commutes with every generator g_d.
-/

namespace OMA.S_mo_263492

open Finset

/-- The quantized moment F_d = sum over b, c of f d b c g_b g_c. -/
def quad {A : Type} [Ring A] [Algebra ℚ A] {n : ℕ} (γ : Fin n → A)
    (f : Fin n → Fin n → Fin n → ℚ) (d : Fin n) : A :=
  ∑ b, ∑ c, f d b c • (γ b * γ c)

/-- The quantized cubic Hamiltonian D = sum over a, b, c of f a b c g_a g_b g_c. -/
def cubic {A : Type} [Ring A] [Algebra ℚ A] {n : ℕ} (γ : Fin n → A)
    (f : Fin n → Fin n → Fin n → ℚ) : A :=
  ∑ a, ∑ b, ∑ c, f a b c • (γ a * γ b * γ c)

theorem main : ∀ (A : Type) [Ring A] [Algebra ℚ A] (n : ℕ) (γ : Fin n → A)
    (f : Fin n → Fin n → Fin n → ℚ),
    (∀ i j, γ i * γ j + γ j * γ i = if i = j then 2 else 0) →
    (∀ a b c, f b a c = -f a b c) →
    (∀ a b c, f a c b = -f a b c) →
    (∀ u v w d, ∑ e, (f u v e * f e w d + f v w e * f e u d + f w u e * f e v d) = 0) →
    (∀ d, γ d * cubic γ f + cubic γ f * γ d = 6 * quad γ f d) ∧
    (∀ x y, quad γ f x * γ y - γ y * quad γ f x = -(4 * ∑ b, f x y b • γ b)) ∧
    (∀ x, quad γ f x * cubic γ f = cubic γ f * quad γ f x) ∧
    (∀ d, cubic γ f * cubic γ f * γ d = γ d * (cubic γ f * cubic γ f)) := by
  sorry

end OMA.S_mo_263492
