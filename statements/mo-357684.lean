import Mathlib

/- Loop space localisation and the Todd class, one Chern root at a time. For the rotation action on the loop space of X the fixed locus is X and the normal bundle of constant loops splits into Fourier modes. A Chern root x of the tangent bundle contributes the weights n u + x and minus n u + x for n at least 1, where u is the equivariant parameter. Normalising by the weights of a trivial line, the truncated Euler class is modeProduct below. With u equal to 2 pi i it converges to sinh(x over 2) divided by (x over 2), so one over the Euler class is the A hat characteristic function. It equals the Todd function after multiplication by exp(x over 2). The same holds for any finite family of Chern roots. -/
namespace OMA.S_mo_357684

open Filter Topology Complex

noncomputable def modeProduct (x : ℂ) (N : ℕ) : ℂ :=
  ∏ n ∈ Finset.range N,
    ((((n : ℂ) + 1) * (2 * Real.pi * I) + x) * (-(((n : ℂ) + 1) * (2 * Real.pi * I)) + x)) /
      ((((n : ℂ) + 1) * (2 * Real.pi * I)) * (-(((n : ℂ) + 1) * (2 * Real.pi * I))))

noncomputable def aHat (x : ℂ) : ℂ := (x / 2) / Complex.sinh (x / 2)

noncomputable def todd (x : ℂ) : ℂ := x / (1 - Complex.exp (-x))

theorem main :
    (∀ x : ℂ, x ≠ 0 → Tendsto (modeProduct x) atTop (𝓝 (Complex.sinh (x / 2) / (x / 2)))) ∧
    (∀ x : ℂ, x ≠ 0 → Complex.sinh (x / 2) ≠ 0 →
      Tendsto (fun N => (modeProduct x N)⁻¹) atTop (𝓝 (aHat x)) ∧
      aHat x * Complex.exp (x / 2) = todd x) ∧
    (∀ (d : ℕ) (x : Fin d → ℂ), (∀ i, x i ≠ 0) → (∀ i, Complex.sinh (x i / 2) ≠ 0) →
      Tendsto (fun N => ∏ i, (modeProduct (x i) N)⁻¹) atTop (𝓝 (∏ i, aHat (x i))) ∧
      ∏ i, todd (x i) = (∏ i, aHat (x i)) * Complex.exp ((∑ i, x i) / 2)) := by
  sorry

end OMA.S_mo_357684
