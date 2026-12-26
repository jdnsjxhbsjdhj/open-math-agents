import Mathlib

/-!
# A question about Fourier transform of function of the type $Q(x)(1+P(x))^{z}$

Source: https://mathoverflow.net/questions/240047

For $x = (x_1, x_2, x_3) \in \mathbb{R}^3$, $\frac{1}{2} < t < 1$, and $s \in \mathbb{R}$, consider
$$f(x) = (x_1 + x_2 + x_3)\bigl(1 + |x|^2 + x_1^2(x_2^2 + x_3^2) + x_2^2 x_3^2\bigr)^{-t + i s}.$$
Since $f \notin L^1(\mathbb{R}^3)$, its Fourier transform $\widehat{f}$ is defined in the sense of
tempered distributions via
$$\int_{\mathbb{R}^3} \widehat{f}(\xi)\,\varphi(\xi)\,d\xi
  = \int_{\mathbb{R}^3} f(x)\,\widehat{\varphi}(x)\,dx
  \qquad (\varphi \in \mathcal{S}(\mathbb{R}^3)),$$
where $\widehat{\varphi}(x) = \int_{\mathbb{R}^3} e^{-i \langle x, \xi \rangle} \varphi(\xi)\,d\xi$.
(Any standard normalization $e^{-2\pi i \langle x, \xi \rangle}$ yields the exact same exponent
region by rescaling $\xi$.)

We state that $\widehat{f}$ is represented by a function $g$ continuous on
$\{\xi \in \mathbb{R}^3 : \xi_1 \xi_2 \xi_3 \neq 0\}$, and that for any $\sigma_1, \sigma_2,
\sigma_3 \ge 0$, there exists $C \ge 0$ such that
$$\|g(\xi)\| \le C\,|\xi_1|^{-\sigma_1} |\xi_2|^{-\sigma_2} |\xi_3|^{-\sigma_3}
  \qquad (|\xi| < 1,\; \xi_1 \xi_2 \xi_3 \neq 0)$$
if and only if $\sigma_1 \ge 2 - 2t$, $\sigma_2 \ge 2 - 2t$, and $\sigma_3 \ge 2 - 2t$.
-/

namespace OMA.S_mo_240047

/-- Euclidean 3-space $\mathbb{R}^3$. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The positive polynomial $1 + |x|^2 + x_1^2(x_2^2 + x_3^2) + x_2^2 x_3^2$ on $\mathbb{R}^3$. -/
noncomputable def polyP (x : R3) : ℝ :=
  1 + ‖x‖ ^ 2 + (x 0) ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (x 1) ^ 2 * (x 2) ^ 2

/-- The function $f(x) = (x_1 + x_2 + x_3) P(x)^{-t + i s}$ on $\mathbb{R}^3$. -/
noncomputable def targetF (t s : ℝ) (x : R3) : ℂ :=
  ((x 0 + x 1 + x 2 : ℝ) : ℂ) * ((polyP x : ℂ) ^ ((-t : ℂ) + (s : ℂ) * Complex.I))

/-- The Fourier transform $\widehat{\varphi}(x) = \int e^{-i \langle x, \xi \rangle} \varphi(\xi)
d\xi$ of a Schwartz test function on $\mathbb{R}^3$. -/
noncomputable def schwartzFourier (φ : SchwartzMap R3 ℂ) (x : R3) : ℂ :=
  ∫ ξ : R3, Complex.exp (-Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ)) * φ ξ

/-- A function $g : \mathbb{R}^3 \to \mathbb{C}$ represents the tempered-distribution Fourier
transform of `targetF t s`, and is continuous away from the coordinate planes. -/
def RepresentsDistFourier (t s : ℝ) (g : R3 → ℂ) : Prop :=
  ContinuousOn g {ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0 ∧ ξ 2 ≠ 0} ∧
    ∀ φ : SchwartzMap R3 ℂ,
      MeasureTheory.Integrable (fun ξ : R3 => g ξ * φ ξ) ∧
        ∫ ξ : R3, g ξ * φ ξ = ∫ x : R3, targetF t s x * schwartzFourier φ x

/-- Characterization of all exponents $\sigma_1, \sigma_2, \sigma_3 \ge 0$ for which the
distributional Fourier transform $\widehat{f}$ satisfies
$\|\widehat{f}(\xi)\| \le C |\xi_1|^{-\sigma_1} |\xi_2|^{-\sigma_2} |\xi_3|^{-\sigma_3}$ for
$|\xi| < 1$ away from the coordinate planes. -/
theorem main :
    ∀ (t s : ℝ), (1 / 2 : ℝ) < t → t < 1 →
      (∃ g : R3 → ℂ, RepresentsDistFourier t s g) ∧
        ∀ (g : R3 → ℂ), RepresentsDistFourier t s g →
          ∀ (σ₁ σ₂ σ₃ : ℝ), 0 ≤ σ₁ → 0 ≤ σ₂ → 0 ≤ σ₃ →
            ((∃ C : ℝ, 0 ≤ C ∧
                ∀ ξ : R3, ‖ξ‖ < 1 → ξ 0 ≠ 0 → ξ 1 ≠ 0 → ξ 2 ≠ 0 →
                  ‖g ξ‖ ≤ C * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃)) ↔
              (2 - 2 * t ≤ σ₁ ∧ 2 - 2 * t ≤ σ₂ ∧ 2 - 2 * t ≤ σ₃)) := by
  sorry

end OMA.S_mo_240047
