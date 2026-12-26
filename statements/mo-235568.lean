import Mathlib

/-!
# Simpson's filtered correspondence on the punctured line in rank one, and the Hodge structure of the fundamental group

Source: https://mathoverflow.net/questions/235568

The post asks why the objects in Simpson's paper on harmonic bundles on noncompact curves (filtered objects with residues)
are the right ones, and what they say about the fundamental group, for instance for a projective line with punctures. We
work out rank one completely on the complement U of finitely many points p i in the complex line (infinity is a further
puncture). There the tame harmonic bundles considered are the explicit ones: the trivial line bundle with the metric
|e| ^ 2 = exp φ, φ = ∑ α i log |z - p i| ^ 2 with α i real, and the Higgs field g dz, g = ∑ b i / (z - p i), b i complex.

1. These are harmonic bundles: g is holomorphic and the metric connection is flat.
2. For every complex λ, the holomorphic bundle with λ-connection attached to the harmonic bundle has the explicit frame v,
   in which the λ-connection has simple poles with residues b i + α i λ - conj (b i) λ ^ 2, and the norm of v grows with
   weights α i - 2 Re (λ conj (b i)). For λ = 0 this is the filtered Higgs bundle, for λ = 1 the filtered flat bundle.
3. For each λ the pair (weight, residue) determines the pair (α, b) and is arbitrary. For λ ≠ 0 the residue alone does not
   determine (α, b): the filtration is needed.
4. The residues, as functions of λ, are exactly the polynomials P of degree at most 2 with P(λ) = - λ ^ 2 conj P(- 1 / conj λ).
   These are the real sections of the line bundle of degree 2 on the twistor line. So each puncture contributes a real
   structure of weight 2, as the first cohomology of U with its Hodge structure of type (1, 1), and not of weight 1 as for
   a compact curve.
5. Relation to the fundamental group. The parallel transport of the flat connection of the harmonic bundle (λ = 1) along a
   closed curve in U is the product of the powers c i ^ (w i), where w i are the winding numbers and
   c i = exp (- 2 π i α i + 4 π Im b i).
6. Local data (c, β) with c a nonzero complex number (the monodromy) and β real (the weight of the filtration of the local
   system, β = weight - Re residue at λ = 1) correspond bijectively to pairs (α, b) with α modulo the integers. The
   monodromy alone does not determine (α, b) up to integers: for real b and α = 0 it is trivial.
-/

open Complex

namespace OMA.S_mo_235568

/-- The operator ∂ / ∂ z. -/
noncomputable def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2

/-- The operator ∂ / ∂ (conj z). -/
noncomputable def dzbar (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

variable {n : ℕ}

/-- The complement of the punctures. -/
def U (p : Fin n → ℂ) : Set ℂ := {z | ∀ i, z ≠ p i}

/-- The logarithm of the metric. -/
noncomputable def φ (p : Fin n → ℂ) (α : Fin n → ℝ) (z : ℂ) : ℝ := ∑ i, α i * Real.log (‖z - p i‖ ^ 2)

/-- The coefficient of the Higgs field. -/
noncomputable def g (p : Fin n → ℂ) (b : Fin n → ℂ) (z : ℂ) : ℂ := ∑ i, b i / (z - p i)

/-- The residue of the λ-connection at a puncture. -/
noncomputable def res (α : ℝ) (b : ℂ) (l : ℂ) : ℂ := b + α * l - (starRingEnd ℂ) b * l ^ 2

/-- The weight at a puncture of the holomorphic bundle underlying the λ-connection. -/
noncomputable def wt (α : ℝ) (b : ℂ) (l : ℂ) : ℝ := α - 2 * (l * (starRingEnd ℂ) b).re

/-- The metric exp ψ on the trivial line bundle and the Higgs field h dz form a harmonic bundle of rank one on V: both are
smooth, the Higgs field is holomorphic, and the curvature of the metric connection d + ∂ ψ vanishes. -/
def IsHarmonic (V : Set ℂ) (ψ : ℂ → ℝ) (h : ℂ → ℂ) : Prop :=
  ∀ z ∈ V, ContDiffAt ℝ ⊤ ψ z ∧ ContDiffAt ℝ ⊤ h z ∧ dzbar h z = 0 ∧ dzbar (dz fun w => (ψ w : ℂ)) z = 0

/-- The section v e of the trivial bundle is a holomorphic frame on V for the holomorphic structure ∂bar + λ conj (h dz)
of the λ-connection of the harmonic bundle (ψ, h), and r dz is the matrix of the λ-connection λ (∂ + ∂ ψ) + h dz in it. -/
def IsFrame (V : Set ℂ) (ψ : ℂ → ℝ) (h : ℂ → ℂ) (l : ℂ) (v r : ℂ → ℂ) : Prop :=
  ∀ z ∈ V, v z ≠ 0 ∧ ContDiffAt ℝ ⊤ v z ∧ dzbar v z + l * (starRingEnd ℂ) (h z) * v z = 0 ∧
    l * (dz v z + dz (fun w => (ψ w : ℂ)) z * v z) + h z * v z = r z * v z

/-- The function f is a flat section along the curve γ, defined on the real line, of the connection
d + ∂ ψ + h dz + conj (h dz) of the harmonic bundle (ψ, h). -/
def IsParallel (ψ : ℂ → ℝ) (h : ℂ → ℂ) (γ f : ℝ → ℂ) : Prop :=
  ∀ t, HasDerivAt f (-((dz (fun w => (ψ w : ℂ)) (γ t) + h (γ t)) * deriv γ t + (starRingEnd ℂ) (h (γ t) * deriv γ t)) * f t) t

/-- The monodromy at a puncture. -/
noncomputable def mon (α : ℝ) (b : ℂ) : ℂ := exp (-2 * Real.pi * I * α + 4 * Real.pi * b.im)

theorem main :
    (∀ (n : ℕ) (p : Fin n → ℂ) (α : Fin n → ℝ) (b : Fin n → ℂ),
      IsHarmonic (U p) (φ p α) (g p b) ∧
      ∀ l : ℂ, ∃ v : ℂ → ℂ, IsFrame (U p) (φ p α) (g p b) l v (fun z => ∑ i, res (α i) (b i) l / (z - p i)) ∧
        ∀ z ∈ U p, ‖v z‖ * Real.exp (φ p α z / 2) = ∏ i, ‖z - p i‖ ^ wt (α i) (b i) l) ∧
    (∀ l : ℂ, Function.Bijective fun x : ℝ × ℂ => (wt x.1 x.2 l, res x.1 x.2 l)) ∧
    (∀ l : ℂ, l ≠ 0 → ¬ Function.Injective fun x : ℝ × ℂ => res x.1 x.2 l) ∧
    (∀ P : Polynomial ℂ, (P.natDegree ≤ 2 ∧ ∀ l : ℂ, l ≠ 0 → P.eval l = -l ^ 2 * (starRingEnd ℂ) (P.eval (-1 / (starRingEnd ℂ) l))) ↔
      ∃ (α : ℝ) (b : ℂ), ∀ l, P.eval l = res α b l) ∧
    (∀ (n : ℕ) (p : Fin n → ℂ) (γ : ℝ → ℂ), ContDiff ℝ 1 γ → (∀ t, γ t ∈ U p) → γ 0 = γ 1 →
      ∃ w : Fin n → ℤ, (∀ i, ∫ t in (0 : ℝ)..1, deriv γ t / (γ t - p i) = 2 * Real.pi * I * w i) ∧
        ∀ (α : Fin n → ℝ) (b : Fin n → ℂ) (f : ℝ → ℂ), IsParallel (φ p α) (g p b) γ f →
          f 1 = (∏ i, mon (α i) (b i) ^ w i) * f 0) ∧
    (∀ (α α' : ℝ) (b b' : ℂ), (mon α b = mon α' b' ∧ wt α b 1 - (res α b 1).re = wt α' b' 1 - (res α' b' 1).re) ↔
      (b = b' ∧ ∃ m : ℤ, α' = α + m)) ∧
    (∀ (c : ℂ) (β : ℝ), c ≠ 0 → ∃ (α : ℝ) (b : ℂ), mon α b = c ∧ wt α b 1 - (res α b 1).re = β) ∧
    (∀ x : ℝ, mon 0 x = 1) := by
  sorry

end OMA.S_mo_235568
