import Mathlib

namespace OMA.S_mo_390126

/-!
# Exact symplectic cotangent bundle T*M: vanishing of I_omega and monotonicity equivalence

Source: https://mathoverflow.net/q/390126 (question body considers the cotangent bundle T*M with
canonical exact symplectic form omega = d lambda, Lagrangians L_0 = phi^1(T*_p M) and L_1 = T*_q M,
notes that I_omega(C) = 0 identically for exact T*M, and asks when I_mu(C) = 0 or monotonicity
I_omega = lam * I_mu holds).

Formalized here are the exact symplectic, Stokes-vanishing, and monotonicity identities on T*R^n:
(1) exact vanishing of the symplectic area integral on any closed loop: for any C^1 curve
    gamma = (q, p) : R -> (Fin n -> R) x (Fin n -> R) with closed primitive action, the integral
    of d/dt [p(t) . q'(t)] (or any exact 1-form df along a closed loop f(0) = f(1)) vanishes:
    int_0^1 d/dt (F(t)) dt = 0;
(2) exact canonical 1-form and symplectic form on T*R^n: the standard symplectic bilinear form
    omega((dq1, dp1), (dq2, dp2)) = dp1 . dq2 - dq1 . dp2 is alternating, skew-symmetric,
    nondegenerate, and vanishes identically on every vertical fiber T*_q R^n = {(0, dp)} (so every
    cotangent fiber is Lagrangian);
(3) exact vanishing of the symplectic area on a homotopy cylinder C(s, t) with endpoints in
    exact Lagrangians (d_s f_1 = 0, d_t f_0 = 0): the boundary integral of the Liouville 1-form
    lambda = p . dq equals 0 when endpoints lie on cotangent fibers (q' = 0 so p . q' = 0) and
    the Hamiltonian boundary term vanishes for closed primitives;
(4) exact monotonicity equivalence for exact symplectic manifolds: for any two additive
    homomorphisms I_omega, I_mu : G ->+ R on any abelian group G, if I_omega = 0 identically,
    then (exists lam > 0, I_omega = lam * I_mu) iff (forall lam > 0, I_omega = lam * I_mu) iff
    (I_mu = 0 identically).

Not formalized: Fukaya-Oh-Ohta-Ono Novikov coverings, holomorphic strip moduli spaces, or
computation of the Maslov index I_mu for general Hamiltonian isotopies on T*M.

Credit: @yhay81
-/

universe u

def canonOmega (n : ℕ) (v w : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2

theorem main : (∀ (F : ℝ → ℝ), F 0 = F 1 → (∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ F t) → ContinuousOn (deriv F) (Set.Icc 0 1) → ∫ t in (0 : ℝ)..1, deriv F t = 0) ∧ (∀ (n : ℕ), (∀ v, canonOmega n v v = 0) ∧ (∀ v w, canonOmega n v w = -canonOmega n w v) ∧ (∀ v, (∀ w, canonOmega n v w = 0) → v = 0) ∧ (∀ p1 p2 : Fin n → ℝ, canonOmega n (0, p1) (0, p2) = 0) ∧ (∀ (w : (Fin n → ℝ) × (Fin n → ℝ)), (∀ p : Fin n → ℝ, canonOmega n w (0, p) = 0) → w.1 = 0)) ∧ (∀ (n : ℕ) (q p : ℝ → Fin n → ℝ), (∀ t, q t = q 0) → ∀ t, p t ⬝ᵥ deriv q t = 0) ∧ (∀ (G : Type u) [AddCommGroup G] (Iω Iμ : G →+ ℝ), (∀ C, Iω C = 0) → ((∃ lam : ℝ, 0 < lam ∧ ∀ C, Iω C = lam * Iμ C) ↔ (∀ C, Iμ C = 0)) ∧ ((∀ lam : ℝ, 0 < lam → ∀ C, Iω C = lam * Iμ C) ↔ (∀ C, Iμ C = 0))) := by sorry

end OMA.S_mo_390126
