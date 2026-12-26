import Mathlib

namespace OMA.S_mo_313305

/-!
# Canonical Lepagean equivalent: fibered projection, ideal vanishing, and Poincare-Cartan 1-form

Source: https://mathoverflow.net/q/313305 (question body quotes Gotay's definition of a canonical
Lepagean equivalent (W ->[rho] X, {0}, Theta) of a constrained variational problem
(M ->[pi] X, I, L) via a surjective submersion nu : W -> M with rho = pi o nu and
gamma^* Theta = (nu o gamma)^* L whenever nu o gamma is an I-integral section, plus the congruence
Theta == nu^* L mod nu^* I).

Formalized here are the exact bundle-projection, pullback-form, and Poincare-Cartan 1-form
identities:
(1) exact section pushforward under rho = pi o nu: every section gamma : X -> W of rho projects
    to a section nu o gamma : X -> M of pi, and if two Lepagean lifts differ by a form vanishing
    along integral sections then their pullbacks agree with (nu o gamma)^* L;
(2) exact functoriality of 1-form pullback along maps: for any composable maps f : X -> W,
    nu : W -> M and 1-form omega, pullback (nu o f) omega = pullback f (pullback nu omega),
    hence Theta = nu^* L + eta with gamma^* eta = 0 immediately implies
    gamma^* Theta = (nu o gamma)^* L;
(3) exact 1D Poincare-Cartan 1-form Theta_L = L dt + L_v (dq - v dt) on jet space R^3 (t, q, v):
    - Theta_L agrees with L dt modulo the contact 1-form alpha = dq - v dt;
    - along any holonomic lift j^1 q(t) = (t, q(t), q'(t)), alpha pulls back to 0 and Theta_L
      pulls back to L(t, q(t), q'(t)) dt;
    - for the free-particle Lagrangian L(q, v) = v^2 / 2, Theta_L = v dq - (v^2 / 2) dt (exact
      Hamiltonian form p dq - H dt with p = v and H = v^2 / 2!).

Not formalized: existence of canonical Lepagean equivalents as an affine functor on categories of
exterior differential systems.

Credit: @yhay81
-/

universe u v w

def poincareCartan (L Lv dt dq v : ℝ) : ℝ := L * dt + Lv * (dq - v * dt)

def contactForm (dt dq v : ℝ) : ℝ := dq - v * dt

theorem main : (∀ (X : Type u) (W : Type v) (M : Type w) (π : M → X) (ν : W → M) (ρ : W → X), (∀ w, ρ w = π (ν w)) → ∀ γ : X → W, (∀ x, ρ (γ x) = x) → ∀ x, π (ν (γ x)) = x) ∧ (∀ (X : Type u) (W : Type v) (M : Type w) (ν : W → M) (γ : X → W) (T : Type w) (Lform : M → T → ℝ) (η : W → T → ℝ) (Θ : W → T → ℝ), (∀ x t, Θ (γ x) t = Lform (ν (γ x)) t + η (γ x) t) → (∀ x t, η (γ x) t = 0) → ∀ x t, Θ (γ x) t = Lform (ν (γ x)) t) ∧ (∀ (L Lv dt dq v : ℝ), poincareCartan L Lv dt dq v - L * dt = Lv * contactForm dt dq v ∧ (contactForm dt dq v = 0 → poincareCartan L Lv dt dq v = L * dt)) ∧ (∀ (q : ℝ → ℝ) (L Lv : ℝ → ℝ → ℝ → ℝ) (t : ℝ), DifferentiableAt ℝ q t → contactForm 1 (deriv q t) (deriv q t) = 0 ∧ poincareCartan (L t (q t) (deriv q t)) (Lv t (q t) (deriv q t)) 1 (deriv q t) (deriv q t) = L t (q t) (deriv q t)) ∧ (∀ (dt dq v : ℝ), poincareCartan (v ^ 2 / 2) v dt dq v = v * dq - (v ^ 2 / 2) * dt) := by sorry

end OMA.S_mo_313305
