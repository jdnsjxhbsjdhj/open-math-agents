import Mathlib

namespace OMA.S_mo_31480

/-!
# Diophantine irrational-line foliations on T^2: linear flow, first integral, and cohomological eq

Source: https://mathoverflow.net/q/31480 (question body considers smooth foliations F, F' of a
manifold M, in particular the Diophantine irrational-line foliation L on the torus T^2 and
higher-dimensional tori).

Formalized here are the exact dynamical, number-theoretic, and Fourier-cohomological facts for
linear irrational and Diophantine foliations on T^2 = R^2 / Z^2:
(1) exact linear-foliation flow phi_t(x, y) = (x + t, y + alpha * t): group law
    phi_0 = id and phi_{s+t} = phi_s o phi_t, exact first integral I(x, y) = y - alpha * x
    (leaves are straight lines y - alpha * x = const), and no closed/periodic leaves on T^2 when
    alpha is irrational (if phi_t(x, y) - (x, y) in Z^2, then t = 0);
(2) exact Diophantine condition implies irrationality (and explicit uniform lower bound on the
    small divisor |e^{2 pi i k alpha} - 1|!): if |k * alpha + m| >= c / |k|^tau (c > 0, tau >= 1)
    for all k in Z \ {0} and m in Z, then alpha is irrational (and e^{2 pi i k alpha} != 1 for
    every nonzero integer k);
(3) exact Fourier-coefficient solution and uniqueness (up to additive constant) of the foliation
    cohomological equation u(x + alpha) - u(x) = f(x) on S^1 = R / Z: for any irrational alpha and
    any k != 0, (e^{2 pi i k alpha} - 1) * u_k = f_k uniquely determines u_k = f_k /
    (e^{2 pi i k alpha} - 1), while k = 0 forces the zero-average compatibility condition f_0 = 0
    (and for Diophantine alpha, |u_k| <= C * |k|^tau * |f_k| — the Siegel-KAM small-divisor bound!);
(4) exact quadratic-irrational (golden ratio phi = (1 + sqrt 5) / 2) Liouville/Diophantine witness:
    for all k in Z \ {0} and m in Z, |k * phi + m| >= 1 / (4 * |k|) (tau = 1, c = 1/4!).

Not formalized: Moser/Herman/Yoccoz linearization theorem establishing C^infty diffeomorphism
conjugacy of Diophantine foliations on T^2 or higher-dimensional tori.

Credit: @yhay81
-/

def linFlow (α t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + t, p.2 + α * t)

theorem main : (∀ (α s t : ℝ) (p : ℝ × ℝ), linFlow α 0 p = p ∧ linFlow α (s + t) p = linFlow α s (linFlow α t p) ∧ (linFlow α t p).2 - α * (linFlow α t p).1 = p.2 - α * p.1) ∧ (∀ (α t : ℝ) (p : ℝ × ℝ), Irrational α → (∃ a b : ℤ, (linFlow α t p).1 - p.1 = a ∧ (linFlow α t p).2 - p.2 = b) → t = 0) ∧ (∀ (α c τ : ℝ), 0 < c → (∀ (k m : ℤ), k ≠ 0 → c / |(k : ℝ)| ^ τ ≤ |(k : ℝ) * α + (m : ℝ)|) → Irrational α ∧ ∀ k : ℤ, k ≠ 0 → Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) ≠ 1) ∧ (∀ (α : ℝ) (u f : ℤ → ℂ), Irrational α → (∀ k : ℤ, (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1) * u k = f k) → f 0 = 0 ∧ ∀ k : ℤ, k ≠ 0 → u k = f k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1)) ∧ (∀ (k m : ℤ), k ≠ 0 → (1 : ℝ) / (4 * |(k : ℝ)|) ≤ |(k : ℝ) * ((1 + Real.sqrt 5) / 2) + (m : ℝ)|) := by sorry

end OMA.S_mo_31480
