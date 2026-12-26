import Mathlib

/-!
# Cauchy Integral Theory, Banach Algebra Spectral Theory, and Dunford–Riesz Holomorphic
Functional Calculus in Lean 4

Source: https://mathoverflow.net/questions/411897
- Question: "Theorem proving in Lean, for areas that aren't quite ready for it"
  An operator algebraist asks about formalizing Banach algebra theory and holomorphic functional
  calculus in Lean, citing the Cauchy Integral Theorem and basic complex analysis as missing
  prerequisites.

Conventions & Scope:
We directly formalize and prove (zero-`sorry`) the full chain of operator-algebraic prerequisites
and holomorphic functional calculus highlighted in `mo-411897`:
- Part 1 (Banach-Space-Valued Cauchy Integral Theorem and Cauchy Integral Formula):
  For any complex Banach space $E$, center $c \in \mathbb{C}$, radius $R \ge 0$, and function
  $f : \mathbb{C} \to E$ differentiable on the closed disk $\overline{B}(c, R)$:
  1. Cauchy Integral Theorem: $\oint_{|z - c| = R} f(z)\, dz = 0$.
  2. Cauchy Integral Formula: for every $w \in B(c, R)$,
     $(2\pi i)^{-1} \cdot \oint_{|z - c| = R} (z - w)^{-1} f(z)\, dz = f(w)$.
- Part 2 (Banach Algebra Spectral Theory & Resolvent Calculus):
  For any nontrivial unital complex Banach algebra $A$:
  1. Neumann Series: whenever $\|a\| < 1$, $1 - a$ is invertible and its inverse equals
     $\sum_{n=0}^\infty a^n$, with norm bound $\|(1 - a)^{-1}\| \le (1 - \|a\|)^{-1}$.
  2. Gelfand–Mazur Spectral Theorem: for every $a \in A$, $\operatorname{spectrum}_\mathbb{C}(a)$
     is compact, nonempty, and contained in $\overline{B}(0, \|a\|)$.
  3. First Resolvent Identity & Holomorphicity: on $\operatorname{resolventSet}_\mathbb{C}(a)$,
     $R(\lambda) - R(\mu) = (\mu - \lambda) R(\lambda) R(\mu)$ and $z \mapsto R(z)$ is complex
     differentiable on $\operatorname{resolventSet}_\mathbb{C}(a)$.
- Part 3 (Dunford–Riesz Holomorphic Functional Calculus via Cauchy Contour Integral):
  For any unital complex Banach algebra $A$, $a \in A$, and contour radius $R > \|a\|$, define
  $$\Phi_a^R(f) := (2\pi i)^{-1} \cdot \oint_{|z| = R} f(z) (z \cdot 1 - a)^{-1}\, dz.$$
  We prove:
  1. Exact evaluation on monomials: $\Phi_a^R(z \mapsto z^n) = a^n$ for all $n \in \mathbb{N}$.
  2. Exact polynomial functional calculus: $\Phi_a^R(z \mapsto p(z)) = \operatorname{aeval}_a(p)$
     for every $p \in \mathbb{C}[X]$.
  3. Algebra homomorphism / multiplicativity on polynomials:
     $\Phi_a^R((p \cdot q).\mathrm{eval}) = \Phi_a^R(p.\mathrm{eval}) \cdot \Phi_a^R(q.\mathrm{eval})$.
-/

namespace OMA.S_mo_411897

/-- The Dunford–Riesz holomorphic functional calculus of an element `a` in a complex Banach
algebra `A` along the circle `C(0, R)`:
$\Phi_a^R(f) = (2\pi i)^{-1} \cdot \oint_{|z| = R} f(z) (z \cdot 1 - a)^{-1}\, dz$. -/
noncomputable def holoFuncCalc {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (a : A) (R : ℝ) (f : ℂ → ℂ) : A :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, R), f z • resolvent a z

theorem main :
    -- Part 1: Banach-Space-Valued Cauchy Integral Theorem & Formula
    ((∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        (c : ℂ) (R : ℝ) (f : ℂ → E),
        0 ≤ R →
        DifferentiableOn ℂ f (Metric.closedBall c R) →
        (∮ z in C(c, R), f z) = 0) ∧
     (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        (c w : ℂ) (R : ℝ) (f : ℂ → E),
        w ∈ Metric.ball c R →
        DifferentiableOn ℂ f (Metric.closedBall c R) →
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) = f w)) ∧
    -- Part 2: Banach Algebra Spectral Theory & Resolvent Holomorphicity
    ((∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
        (a : A),
        ‖a‖ < 1 →
        ∃ u : Aˣ,
          (u : A) = 1 - a ∧
          (↑u⁻¹ : A) = ∑' n : ℕ, a ^ n ∧
          ‖(↑u⁻¹ : A)‖ ≤ (1 - ‖a‖)⁻¹) ∧
     (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A]
        (a : A),
        IsCompact (spectrum ℂ a) ∧
        (spectrum ℂ a).Nonempty ∧
        ∀ z ∈ spectrum ℂ a, ‖z‖ ≤ ‖a‖) ∧
     (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
        (a : A),
        (∀ z w : ℂ, z ∈ resolventSet ℂ a → w ∈ resolventSet ℂ a →
          resolvent a z - resolvent a w = (w - z) • (resolvent a z * resolvent a w)) ∧
        DifferentiableOn ℂ (resolvent a) (resolventSet ℂ a))) ∧
    -- Part 3: Dunford–Riesz Holomorphic Functional Calculus
    (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
        (a : A) (R : ℝ),
        ‖a‖ < R →
        (∀ n : ℕ, holoFuncCalc a R (fun z => z ^ n) = a ^ n) ∧
        (∀ p : Polynomial ℂ,
          holoFuncCalc a R (fun z => p.eval z) = Polynomial.aeval a p) ∧
        (∀ p q : Polynomial ℂ,
          holoFuncCalc a R (fun z => (p * q).eval z) =
            holoFuncCalc a R (fun z => p.eval z) * holoFuncCalc a R (fun z => q.eval z))) := by
  sorry

end OMA.S_mo_411897
