import Mathlib

namespace OMA.S_mo_195967

/-!
# Kodaira-Spencer deformation obstructions: DGLA Maurer-Cartan hierarchy and cocycle closure

Source: https://mathoverflow.net/q/195967 (question body recalls Kodaira-Spencer deformations of
a compact complex manifold M, infinitesimal deformations theta in H^1(M, Theta), and higher
obstructions obtained by differentiating the 1-cocycle equation, starting with the primary
obstruction [theta, theta] in H^2(M, Theta)).

Formalized here are the exact differential-graded Lie algebra (DGLA) Maurer-Cartan obstruction
identities:
(1) exact cocycle closure of the primary obstruction [theta_1, theta_1]: in a DGLA model where
    d is a degree-1 derivation on degree-1 elements (d [a, b] = [d a, b] - [a, d b] and
    [a, b] = [b, a] on degree 1), d theta_1 = 0 implies d [theta_1, theta_1] = 0 (so the primary
    obstruction is automatically a 2-cocycle defining a class in H^2!);
(2) exact cocycle closure of the secondary obstruction [theta_1, theta_2]: given d theta_1 = 0,
    d theta_2 + (1/2) [theta_1, theta_1] = 0 (primary obstruction vanishes via theta_2!), and the
    graded Jacobi identity [theta_1, [theta_1, theta_1]] = 0 (char != 2), we have
    d [theta_1, theta_2] = 0 (so the secondary obstruction automatically defines a class in H^2!);
(3) exact Maurer-Cartan order-by-order expansion up to O(t^3) for theta(t) = t * theta_1 +
    t^2 * theta_2 + t^3 * theta_3: d(theta(t)) + (1/2) [theta(t), theta(t)] has coefficients
    d theta_1 (at t^1), d theta_2 + (1/2)[theta_1, theta_1] (at t^2), and
    d theta_3 + [theta_1, theta_2] (at t^3);
(4) exact unobstructedness of abelian DGLAs (model of Bogomolov-Tian-Todorov): when [a, b] = 0
    for all a, b, every 1-cocycle theta_1 generates an exact solution theta(t) = t * theta_1 of
    the Maurer-Cartan equation for all t.

Not formalized: Artin approximation, non-existence of a universal order N for obstructions on
SL(2, C)/Gamma (Ghys, Rollenske), or the Kodaira-Spencer-Kuranishi completeness theorem.

Credit: @yhay81
-/

universe u v

theorem main : (∀ (K : Type u) [Field K] (L1 L2 L3 : Type v) [AddCommGroup L1] [Module K L1] [AddCommGroup L2] [Module K L2] [AddCommGroup L3] [Module K L3] (d1 : L1 →ₗ[K] L2) (d2 : L2 →ₗ[K] L3) (br11 : L1 →ₗ[K] L1 →ₗ[K] L2) (br12 : L1 →ₗ[K] L2 →ₗ[K] L3) (br21 : L2 →ₗ[K] L1 →ₗ[K] L3), (∀ a b : L1, d2 (br11 a b) = br21 (d1 a) b - br12 a (d1 b)) → (∀ a b : L1, br11 a b = br11 b a) → (2 : K) ≠ 0 → (∀ θ1 : L1, d1 θ1 = 0 → d2 (br11 θ1 θ1) = 0) ∧ (∀ (θ1 : L1) (θ2 : L1), d1 θ1 = 0 → d1 θ2 = -((2 : K)⁻¹ • br11 θ1 θ1) → br12 θ1 (br11 θ1 θ1) = 0 → d2 (br11 θ1 θ2) = 0)) ∧ (∀ (K : Type u) [Field K] (L1 L2 : Type v) [AddCommGroup L1] [Module K L1] [AddCommGroup L2] [Module K L2] (d1 : L1 →ₗ[K] L2) (br : L1 →ₗ[K] L1 →ₗ[K] L2) (θ1 θ2 θ3 : L1) (t : K), (2 : K) ≠ 0 → (∀ a b, br a b = br b a) → let θ := t • θ1 + t ^ 2 • θ2 + t ^ 3 • θ3; d1 θ + (2 : K)⁻¹ • br θ θ = t • d1 θ1 + t ^ 2 • (d1 θ2 + (2 : K)⁻¹ • br θ1 θ1) + t ^ 3 • (d1 θ3 + br θ1 θ2) + t ^ 4 • (br θ1 θ3 + (2 : K)⁻¹ • br θ2 θ2) + t ^ 5 • br θ2 θ3 + t ^ 6 • ((2 : K)⁻¹ • br θ3 θ3)) ∧ (∀ (K : Type u) [Field K] (L1 L2 : Type v) [AddCommGroup L1] [Module K L1] [AddCommGroup L2] [Module K L2] (d1 : L1 →ₗ[K] L2) (θ1 : L1) (t : K), d1 θ1 = 0 → d1 (t • θ1) + (2 : K)⁻¹ • (0 : L2) = 0) := by sorry

end OMA.S_mo_195967
