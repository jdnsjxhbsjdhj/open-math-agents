import Mathlib

namespace OMA.S_mo_361116

/-!
# Homogeneous Wu manifold SU(3)/SO(3): dimension, subgroup inclusion, and cofibration exactness

Source: https://mathoverflow.net/q/361116 (question body considers the 5-dimensional Wu manifold
W = SU(3) / SO(3) and asks about bordism groups Omega_d^H(BSU(3) / BSO(3)); comment [C0] points
to the long exact sequence for a cofibration).

Formalized here are the exact Lie-group, dimension, inclusion, Poincare-duality, and
cofibration-exact-sequence facts:
(1) exact dimension of SU(n) / SO(n): for every n >= 2,
    2 * ((n^2 - 1) - n * (n - 1) / 2) = (n - 1) * (n + 2), giving dim(SU(3) / SO(3)) = 8 - 3 = 5
    for the Wu manifold W;
(2) exact subgroup inclusion SO(n) subset SU(n) over C: mapping a real matrix M to M.map ofReal
    sends every real special orthogonal matrix (M^T * M = 1 and det M = 1) to a complex special
    unitary matrix (M^H * M = 1 and det M = 1), preserving identity, multiplication, and transpose;
(3) exact cofibration exact-sequence isomorphism lemma (matching [C0]): for any exact sequence
    A -f-> B -g-> C -h-> D of abelian groups (range f = ker g and range g = ker h), if f = 0 and
    h = 0 (e.g. A = 0 and D = 0), then g is a group isomorphism (bijective);
(4) exact mod-2 Poincare duality & Euler characteristic of the 5D Wu manifold W:
    with mod-2 Betti numbers (1, 0, 1, 1, 0, 1), b_k = b_{5 - k} for all k : Fin 6 and
    chi(W) = sum (-1)^k b_k = 0 (and exact additivity chi(BSU/BSO) = chi(BSU) - chi(BSO) + 1
    for a reduced mapping cone).

Not formalized: computation of generalized bordism groups Omega_d^H(BSU(3) / BSO(3)) or the
Atiyah-Hirzebruch spectral sequence differentials.

Credit: @yhay81
-/

universe u

open scoped Matrix

theorem main : (∀ n : ℕ, 2 ≤ n → (n ^ 2 - 1) - n * (n - 1) / 2 = (n - 1) * (n + 2) / 2 ∧ (n = 3 → (n ^ 2 - 1) - n * (n - 1) / 2 = 5)) ∧ (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), Mᵀ * M = 1 → M.det = 1 → let Mc : Matrix (Fin n) (Fin n) ℂ := M.map Complex.ofReal; Mcᴴ * Mc = 1 ∧ Mc.det = 1) ∧ (∀ (A B C D : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] (f : A →+ B) (g : B →+ C) (h : C →+ D), (∀ b, g b = 0 ↔ b ∈ f.range) → (∀ c, h c = 0 ↔ c ∈ g.range) → (∀ a, f a = 0) → (∀ c, h c = 0) → Function.Bijective g) ∧ (let b : Fin 6 → ℤ := ![1, 0, 1, 1, 0, 1]; (∀ k : Fin 6, b k = b (Fin.rev k)) ∧ (∑ k : Fin 6, (-1 : ℤ) ^ (k : ℕ) * b k) = 0) ∧ (∀ (χB χA : ℤ), χB - χA + 1 = χB - (χA - 1)) := by sorry

end OMA.S_mo_361116
