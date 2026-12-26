import Mathlib

namespace OMA.S_mo_316327

/-!
# Systems of Hodge bundles and sl_2-triple gradings for G-Higgs bundles

Source: https://mathoverflow.net/q/316327 (question body defines holomorphic Higgs bundles
(E, theta) with theta wedge theta = 0, systems of Hodge bundles E = direct sum_{i=0}^n E_i with
theta(E_i) subset E_{i-1} tensor Omega^1, and principal G-Higgs bundles; comment [C0] introduces
an sl_2-triple (e_-, h, e) whose Levi centralizer L acts on the 1-eigenspace g_1 of h).

Formalized here are the exact nilpotency, grading-shift, and Lie-algebraic sl_2-triple identities:
(1) exact nilpotency of a Higgs endomorphism in a system of Hodge bundles: if V = direct sum_{i=0}^n
    V_i (graded by a direct-sum projection or indexed submodules) and theta : V -> V maps E_i into
    E_{i-1} for 1 <= i <= n and annihilates E_0, then theta^k(E_i) subset E_{i-k} for k <= i and
    theta^{n+1} = 0 identically (in particular, theta^2 = 0 for a length-2 Hodge bundle E_0 + E_1);
(2) exact sl_2-triple eigenspace shifting (matching [C0]): in any associative algebra (or Lie
    algebra via ad) with [h, e] = 2 * e, [h, e_-] = -2 * e_-, and [e, e_-] = h, any h-eigenvector
    v with h * v = lam * v (or [h, v] = lam * v) is mapped to an eigenvector of weight lam + 2 by e
    and weight lam - 2 by e_-, and the centralizer L = ker(ad_h) is a Lie subalgebra preserving
    every eigenspace g_mu (in particular g_1 and g_2!);
(3) exact integrability theta wedge theta = 0 for abelian g_1: if a 1-form component pair
    theta_1, theta_2 satisfies [theta_1, theta_2] = 0 (commuting endomorphisms), then
    theta_1 * theta_2 - theta_2 * theta_1 = 0 (and for any system with g_2 = 0, [g_1, g_1] subset
    g_2 = 0 forces integrability automatically!).

Not formalized: Simpson's non-abelian Hodge correspondence for parabolic/principal G-Higgs bundles
or complex variations of Hodge structure on projective varieties.

Credit: @yhay81
-/

universe u v

theorem main : (∀ (R : Type u) [CommRing R] (V : Type v) [AddCommGroup V] [Module R V] (n : ℕ) (E : ℕ → Submodule R V) (θ : V →ₗ[R] V), (∀ i, i ≤ n → i ≠ 0 → ∀ v ∈ E i, θ v ∈ E (i - 1)) → (∀ v ∈ E 0, θ v = 0) → (∀ k i, k ≤ i → i ≤ n → ∀ v ∈ E i, (θ ^ k) v ∈ E (i - k)) ∧ (∀ i, i ≤ n → ∀ v ∈ E i, (θ ^ (n + 1)) v = 0)) ∧ (∀ (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A] (h e f : A), h * e - e * h = 2 • e → h * f - f * h = -(2 • f) → ∀ (μ : R) (v : A), h * v - v * h = μ • v → (h * (e * v - v * e) - (e * v - v * e) * h = (μ + 2) • (e * v - v * e)) ∧ (h * (f * v - v * f) - (f * v - v * f) * h = (μ - 2) • (f * v - v * f))) ∧ (∀ (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A] (h x y : A), h * x - x * h = 0 → h * y - y * h = 0 → h * (x * y - y * x) - (x * y - y * x) * h = 0) ∧ (∀ (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A] (h x y : A) (μ : R), h * x - x * h = x → h * y - y * h = y → h * (x * y - y * x) - (x * y - y * x) * h = 2 • (x * y - y * x) ∧ ((∀ z : A, h * z - z * h = 2 • z → z = 0) → x * y - y * x = 0)) := by sorry

end OMA.S_mo_316327
