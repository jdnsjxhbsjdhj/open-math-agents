import Mathlib

/-!
# Faltings height versus the height of the moduli point: the archimedean term for elliptic curves

Source: https://mathoverflow.net/questions/316771

The post recalls that |h_F(E) - h(j_E) / 12| is bounded in terms of h(j_E) (Silverman, Heights
and elliptic curves, Proposition 2.1) and asks whether such comparisons extend to abelian
varieties and moduli points. The only place where the two heights differ by an unbounded amount
is the archimedean contribution near the cusp of the moduli space. For E = C / (Z + tau Z) the
archimedean term of the Faltings height is -(1/12) log(|Delta(tau)| (Im tau)^6), with Delta the
modular discriminant (Mathlib ModularForm.discriminant), while near the cusp the archimedean
term of h(j) / 12 is (1/12) log |1/q| = 2 pi Im(tau) / 12.

The theorem main states:
1. the Faltings metric |Delta(tau)| (Im tau)^6 is positive and SL(2, Z) invariant, so the
   archimedean Faltings term is a function on the moduli space Y(1);
2. |Delta(tau)| exp(2 pi Im tau) tends to 1 at the cusp;
3. the archimedean Faltings term equals 2 pi Im(tau) / 12 - (1/2) log Im(tau) + o(1) at the cusp;
4. hence its difference with 2 pi Im(tau) / 12 is unbounded: it grows like (1/2) log Im(tau),
   that is like (1/2) log log of the moduli coordinate, so a logarithmic error term in the
   comparison is unavoidable and comes exactly from the factor (Im tau)^6 of the metric.
-/

namespace OMA.S_mo_316771

/-- The Faltings (Petersson) metric of the Hodge bundle: |Delta(tau)| (Im tau)^6. -/
noncomputable def faltingsMetric (τ : UpperHalfPlane) : ℝ :=
  ‖ModularForm.discriminant τ‖ * τ.im ^ 6

/-- The archimedean contribution to the Faltings height of C / (Z + tau Z). -/
noncomputable def hFinfty (τ : UpperHalfPlane) : ℝ :=
  -(1 / 12) * Real.log (faltingsMetric τ)

theorem main :
    (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane),
      faltingsMetric (γ • τ) = faltingsMetric τ) ∧
    (∀ τ : UpperHalfPlane, 0 < faltingsMetric τ) ∧
    Filter.Tendsto (fun τ : UpperHalfPlane =>
      ‖ModularForm.discriminant τ‖ * Real.exp (2 * Real.pi * τ.im))
      UpperHalfPlane.atImInfty (nhds 1) ∧
    Filter.Tendsto (fun τ : UpperHalfPlane =>
      hFinfty τ - 2 * Real.pi * τ.im / 12 + (1 / 2) * Real.log τ.im)
      UpperHalfPlane.atImInfty (nhds 0) ∧
    (∀ C : ℝ, ∀ᶠ τ in UpperHalfPlane.atImInfty,
      C < |hFinfty τ - 2 * Real.pi * τ.im / 12|) := by
  sorry

end OMA.S_mo_316771
