import Mathlib

namespace OMA.S_mo_23792

/-!
# 1D Schrodinger scattering: Wronskian constancy, unitarity |R|^2 + |T|^2 = 1, and free Jost functions

Source: https://mathoverflow.net/q/23792 (question body introduces the 1D Schrodinger operator
L(q) = -d_x^2 + q(x) with real decaying potential q, Jost solutions f_+, f_- solving
L(q) f = k^2 f, and reflection coefficient R_+ defined by the scattering relation
f_+ = conj f_- + R_+ f_-, asking about regularity of q |-> R_+).

Formalized here are the exact analytic ODE and scattering identities for any real potential
q : R -> R and real frequency k : R:
(1) exact Wronskian constancy: for any two functions u, v : R -> C solving
    -u''(x) + q(x) u(x) = k^2 u(x) and -v''(x) + q(x) v(x) = k^2 v(x) everywhere on R,
    their Wronskian W(u, v)(x) = u(x) v'(x) - u'(x) v(x) is constant on R;
(2) exact conjugation symmetry and imaginary self-Wronskian: if u solves -u'' + q u = k^2 u
    with real q, k, then conj u also solves it, so W(u, conj u) is constant and purely imaginary
    (re(W(u, conj u)) = 0);
(3) exact scattering unitarity identity: if W(f_+, conj f_+) = -2 i k, W(f_-, conj f_-) = 2 i k
    (matching f_+(x) ~ e^{i k x} at +inf and f_-(x) ~ e^{-i k x} at -inf), k != 0, and
    f_+ = a * conj f_- + b * f_- (with transmission T = 1/a and reflection R = b/a), then
    |a|^2 - |b|^2 = 1, hence |R|^2 + |T|^2 = 1 and |R| <= 1, and W(f_+, f_-) = -2 i k * a;
(4) exact free-potential (q = 0) Jost functions f_+(x) = exp(i k x), f_-(x) = exp(-i k x):
    both solve -f'' = k^2 f everywhere on R and have Wronskian W(f_+, f_-)(x) = -2 i k.

Not formalized: regularity of the forward scattering map q |-> R_+ in weighted Sobolev spaces.

Credit: @yhay81
-/

noncomputable def wronsk (u v : ℝ → ℂ) (x : ℝ) : ℂ :=
  u x * deriv v x - deriv u x * v x

def isSchrSol (q : ℝ → ℝ) (k : ℝ) (u : ℝ → ℂ) : Prop :=
  (∀ x : ℝ, DifferentiableAt ℝ u x) ∧
  (∀ x : ℝ, DifferentiableAt ℝ (deriv u) x) ∧
  ∀ x : ℝ, -deriv (deriv u) x + (q x : ℂ) * u x = ((k : ℂ) ^ 2) * u x

theorem main : (∀ (q : ℝ → ℝ) (k : ℝ) (u v : ℝ → ℂ), isSchrSol q k u → isSchrSol q k v → ∀ x y : ℝ, wronsk u v x = wronsk u v y) ∧ (∀ (q : ℝ → ℝ) (k : ℝ) (u : ℝ → ℂ), isSchrSol q k u → isSchrSol q k (fun x => starRingEnd ℂ (u x)) ∧ (∀ x y : ℝ, wronsk u (fun t => starRingEnd ℂ (u t)) x = wronsk u (fun t => starRingEnd ℂ (u t)) y) ∧ ∀ x : ℝ, (wronsk u (fun t => starRingEnd ℂ (u t)) x).re = 0) ∧ (∀ (k : ℝ) (fp fm : ℝ → ℂ) (a b : ℂ), k ≠ 0 → (∀ x, DifferentiableAt ℝ fp x) → (∀ x, DifferentiableAt ℝ fm x) → wronsk fp (fun t => starRingEnd ℂ (fp t)) 0 = -2 * Complex.I * (k : ℂ) → wronsk fm (fun t => starRingEnd ℂ (fm t)) 0 = 2 * Complex.I * (k : ℂ) → (∀ x, fp x = a * starRingEnd ℂ (fm x) + b * fm x) → ‖a‖ ^ 2 - ‖b‖ ^ 2 = 1 ∧ a ≠ 0 ∧ ‖b / a‖ ^ 2 + ‖(1 : ℂ) / a‖ ^ 2 = 1 ∧ ‖b / a‖ ≤ 1 ∧ wronsk fp fm 0 = -2 * Complex.I * (k : ℂ) * a) ∧ (∀ k : ℝ, let fp := fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)); let fm := fun x : ℝ => Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)); isSchrSol (fun _ => 0) k fp ∧ isSchrSol (fun _ => 0) k fm ∧ ∀ x : ℝ, wronsk fp fm x = -2 * Complex.I * (k : ℂ)) := by sorry

end OMA.S_mo_23792
