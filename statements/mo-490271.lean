import Mathlib

/-!
# What a solved prescribed curvature equation gives: the Miyaoka-Yau inequality for Kaehler-Einstein curvature

Source: https://mathoverflow.net/questions/490271
Credit: @Kay0k1

The post asks for examples of what one gets after a prescribed curvature problem is solved.  main proves one such example from complex
geometry: the step from the Kaehler-Einstein equation Ric = lam g (solved by Aubin and Yau if c_1 < 0 and by Yau if c_1 = 0) to the
inequality of Miyaoka and Yau between Chern numbers, with the case of equality.

Dictionary.  Fix a point x of a Kaehler manifold of complex dimension n and a unitary frame, so that the metric is the sum of the
|dz_k|^2.  The curvature is the array R i j k l = R_(i jbar k lbar).  The curvature matrix has the entries
Omega_ij = sum over k, l of R i j k l dz_k dzbar_l.  By Chern and Weil, c_1 = (i/2 pi) tr Omega and
c_2 = (i/2 pi)^2 ((tr Omega)^2 - tr Omega^2) / 2.  For (1,1)-forms a and b with coefficients a k l and b k l,
(i/2)^2 a b omega^(n-2) / (n-2)! = wedge a b vol.  So up to the factor 1/pi^2, c1Sq R and c2 R below are the densities of
c_1^2 omega^(n-2) / (n-2)! and c_2 omega^(n-2) / (n-2)!.  They do not depend on the unitary frame.
-/

namespace OMA.S_mo_490271

open MeasureTheory

/-- The symmetries of the curvature tensor of a Kaehler metric, in a unitary frame. -/
structure IsKaehlerCurvature {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ) : Prop where
  symm_left : ∀ i j k l, R i j k l = R k j i l
  symm_right : ∀ i j k l, R i j k l = R i l k j
  conj_symm : ∀ i j k l, starRingEnd ℂ (R i j k l) = R j i l k

/-- The Ricci form, that is, the trace of the curvature matrix. -/
def ricci {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ) (k l : Fin n) : ℂ := ∑ i, R i i k l

/-- The prescribed curvature equation Ric = lam g. -/
def IsEinstein {n : ℕ} (lam : ℝ) (R : Fin n → Fin n → Fin n → Fin n → ℂ) : Prop :=
  ∀ k l, ricci R k l = if k = l then (lam : ℂ) else 0

/-- The density of the product of two (1,1)-forms with omega^(n-2) / (n-2)!. -/
def wedge {n : ℕ} (a b : Fin n → Fin n → ℂ) : ℂ := ∑ k, ∑ l, (a k k * b l l - a k l * b l k)

/-- The density of c_1^2. -/
noncomputable def c1Sq {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ) : ℝ := (wedge (ricci R) (ricci R)).re

/-- The density of c_2. -/
noncomputable def c2 {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ) : ℝ :=
  ((wedge (ricci R) (ricci R) - ∑ i, ∑ j, wedge (R i j) (R j i)) / 2).re

/-- The curvature tensor of a space of constant holomorphic sectional curvature with Einstein constant lam: complex projective space
for lam > 0, flat space for lam = 0, the complex ball for lam < 0. -/
noncomputable def modelCurvature (n : ℕ) (lam : ℝ) (i j k l : Fin n) : ℂ :=
  (lam / (n + 1) : ℂ) * ((if i = j then 1 else 0) * (if k = l then 1 else 0) + (if i = l then 1 else 0) * (if k = j then 1 else 0))

theorem main :
    -- at each point: the Einstein equation gives the inequality, and equality holds only for the model curvature
    (∀ (n : ℕ) (lam : ℝ) (R : Fin n → Fin n → Fin n → Fin n → ℂ), 0 < n → IsKaehlerCurvature R → IsEinstein lam R →
      c1Sq R ≤ 2 * (n + 1) / n * c2 R ∧ (c1Sq R = 2 * (n + 1) / n * c2 R ↔ R = modelCurvature n lam)) ∧
    -- integrated over a compact manifold: the inequality of Chern numbers, and its case of equality
    (∀ (n : ℕ) (lam : ℝ) (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (vol : Measure X) [IsFiniteMeasure vol] [vol.IsOpenPosMeasure] (R : X → Fin n → Fin n → Fin n → Fin n → ℂ), 0 < n →
      (∀ x, IsKaehlerCurvature (R x)) → (∀ x, IsEinstein lam (R x)) →
      Continuous (fun x => c1Sq (R x)) → Continuous (fun x => c2 (R x)) →
        ∫ x, c1Sq (R x) ∂vol ≤ 2 * (n + 1) / n * ∫ x, c2 (R x) ∂vol ∧
        (∫ x, c1Sq (R x) ∂vol = 2 * (n + 1) / n * ∫ x, c2 (R x) ∂vol ↔ ∀ x, R x = modelCurvature n lam)) ∧
    -- the model curvature is a solution of the equation
    (∀ (n : ℕ) (lam : ℝ), IsKaehlerCurvature (modelCurvature n lam) ∧ IsEinstein lam (modelCurvature n lam)) ∧
    -- without the equation the inequality fails, already for surfaces
    (∃ R : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ, IsKaehlerCurvature R ∧ 3 * c2 R < c1Sq R) := by
  sorry

end OMA.S_mo_490271
