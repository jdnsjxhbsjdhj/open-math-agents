import Mathlib

/-!
# Fefferman, Lemma 5: which cancellation of the kernel gives the decay in estimate (23)

Source: https://mathoverflow.net/questions/272525

The post is puzzled by the condition phi_k(xi0) = 0 imposed on a kernel phi_k supported in a
tiny interval of radius r, and by estimate (23), which gains an arbitrary power of a small
parameter for the convolution of phi_k with good functions; an approximate identity cannot give
such a gain.

Here modConv phi xi0 G x is the convolution at x of phi with the function exp(i xi0 t) G(t),
a function of frequency xi0 with smooth amplitude G, and moment phi xi0 k is the k-th moment of
phi modulated to frequency xi0; up to the factor (-i)^k it is the k-th derivative at xi0 of
the Fourier transform of phi. The theorem main states:
1. (sufficiency) if phi is integrable, supported in [-r, r], and its Fourier transform
   vanishes to order M at xi0 (moments 0, ..., M-1 vanish), then for every amplitude G of
   class C^M whose M-th derivative is bounded by A, the convolution is bounded by
   A (2r)^M / (M-1)! times the L^1 norm of phi: a gain of r^M;
2. (necessity) if any estimate of this type holds, even at the single point 0 and with any
   constant, then the Fourier transform of phi vanishes at xi0.
So the cancellation behind (23) is a condition on the Fourier transform of the kernel at xi0.
-/

namespace OMA.S_mo_272525

open MeasureTheory

/-- The convolution of phi with t ↦ exp(i xi0 t) G(t), evaluated at x. -/
noncomputable def modConv (phi : ℝ → ℂ) (xi0 : ℝ) (G : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, phi y * (Complex.exp (((xi0 * (x - y) : ℝ) : ℂ) * Complex.I) * G (x - y))

/-- The k-th moment of phi modulated to frequency xi0, the integral of
phi(y) exp(-i xi0 y) y^k. -/
noncomputable def moment (phi : ℝ → ℂ) (xi0 : ℝ) (k : ℕ) : ℂ :=
  ∫ y, phi y * Complex.exp (((-(xi0 * y) : ℝ) : ℂ) * Complex.I) * ((y : ℝ) : ℂ) ^ k

theorem main :
    (∀ (M : ℕ) (r A xi0 : ℝ) (phi G : ℝ → ℂ), 0 < M → 0 < r →
      Integrable phi → (∀ y : ℝ, r < |y| → phi y = 0) →
      (∀ k : ℕ, k < M → moment phi xi0 k = 0) →
      ContDiff ℝ M G → (∀ t : ℝ, ‖iteratedDeriv M G t‖ ≤ A) →
      ∀ x : ℝ, ‖modConv phi xi0 G x‖
        ≤ A * (2 * r) ^ M / ((M - 1).factorial : ℝ) * ∫ y, ‖phi y‖) ∧
    (∀ (M : ℕ) (C xi0 : ℝ) (phi : ℝ → ℂ), 0 < M →
      (∀ (G : ℝ → ℂ) (A : ℝ), ContDiff ℝ M G → (∀ t : ℝ, ‖iteratedDeriv M G t‖ ≤ A) →
        ‖modConv phi xi0 G 0‖ ≤ C * A) →
      moment phi xi0 0 = 0) := by
  sorry

end OMA.S_mo_272525
