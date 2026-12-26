import Mathlib

namespace OMA.S_mo_154463

/-!
# Beauville-Bogomolov orthogonality and Hodge index signature (1, m) for hyperkahler periods

Source: https://mathoverflow.net/q/154463 (question body asks why in the Kuranishi family
f : X -> M of a projective hyperkahler manifold X with hyperplane class h, the projective
locus P equals M_h = {m in M : P_X(m) perp h} with respect to the Beauville-Bogomolov form
on H^2(X, C)).

Formalized here are the exact linear-algebraic and Hodge-index theorems on the signature
(3, m) Beauville-Bogomolov bilinear form B on H^2(X, R) ~= R^{3+m} and its complex
bilinear extension B_C on C^{3+m}:
(1) for a real class h and a (2,0)-period sigma = u + i v (u, v real),
    B_C(sigma, h) = 0 iff B(u, h) = 0 and B(v, h) = 0 (characterizing h in H^{1,1}(X_m));
(2) period-domain positivity: B_C(sigma, sigma) = 0 and Re B_C(sigma, conj sigma) > 0
    iff B(u, u) = B(v, v) > 0 and B(u, v) = 0 (so u, v span a positive-definite 2-plane);
(3) Hodge index theorem on span{u, v}^perp: whenever h is orthogonal to the positive 2-plane
    span{u, v} and satisfies B(h, h) > 0 (as for an ample/hyperplane class), every nonzero
    vector w in span{u, v, h}^perp satisfies B(w, w) < 0 (signature (1, m) on H^{1,1}(X_m));
(4) projective invariance: for any nonzero scalar c in C, B_C(c * sigma, h) = 0 iff
    B_C(sigma, h) = 0 (so orthogonality depends only on the line [sigma] in P(H^2(X, C))).

Not formalized: the projectivity criterion of Huybrechts (existence of an integral (1,1)-class
with q(h) > 0 implies projectivity for a very general point of M_h) or local Torelli.

Credit: @yhay81
-/

theorem main : ∀ (m : ℕ), let B : (Fin (3 + m) → ℝ) → (Fin (3 + m) → ℝ) → ℝ := fun x y => (∑ i : Fin 3, x (Fin.castAdd m i) * y (Fin.castAdd m i)) - (∑ j : Fin m, x (Fin.natAdd 3 j) * y (Fin.natAdd 3 j)); let BC : (Fin (3 + m) → ℂ) → (Fin (3 + m) → ℂ) → ℂ := fun x y => (∑ i : Fin 3, x (Fin.castAdd m i) * y (Fin.castAdd m i)) - (∑ j : Fin m, x (Fin.natAdd 3 j) * y (Fin.natAdd 3 j)); (∀ (u v h : Fin (3 + m) → ℝ), BC (fun k => (u k : ℂ) + Complex.I * (v k : ℂ)) (fun k => (h k : ℂ)) = 0 ↔ B u h = 0 ∧ B v h = 0) ∧ (∀ (u v : Fin (3 + m) → ℝ), (BC (fun k => (u k : ℂ) + Complex.I * (v k : ℂ)) (fun k => (u k : ℂ) + Complex.I * (v k : ℂ)) = 0 ∧ 0 < (BC (fun k => (u k : ℂ) + Complex.I * (v k : ℂ)) (fun k => (u k : ℂ) - Complex.I * (v k : ℂ))).re) ↔ (B u u = B v v ∧ B u v = 0 ∧ 0 < B u u)) ∧ (∀ (u v h w : Fin (3 + m) → ℝ), B u u = B v v → B u v = 0 → 0 < B u u → B u h = 0 → B v h = 0 → 0 < B h h → B u w = 0 → B v w = 0 → B h w = 0 → w ≠ 0 → B w w < 0) ∧ (∀ (c : ℂ) (σ η : Fin (3 + m) → ℂ), c ≠ 0 → (BC (fun k => c * σ k) η = 0 ↔ BC σ η = 0)) := by sorry

end OMA.S_mo_154463
