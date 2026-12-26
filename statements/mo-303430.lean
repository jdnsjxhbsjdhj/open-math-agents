import Mathlib

/-!
# The Cole-Hopf transform, tilt invariance and the 1:2:3 scaling of the KPZ equation

Source: https://mathoverflow.net/questions/303430
Credit: @Kay0k1

The post asks what KPZ is about and how to approach it systematically. An exposition is not a formal
statement. What is stated here are three structural facts on which introductions to the subject
rest, for the equation h_t = nu h_xx + (lam / 2) (h_x)^2 + xi with a given forcing function xi and
twice continuously differentiable h: the Cole-Hopf transform to a linear equation, the invariance
under tilts, and the scaling behaviour, which singles out the exponents 1/2 and 3/2.
-/

namespace OMA.S_mo_303430

/-- Time derivative. The first argument of a height function is time, the second is space. -/
noncomputable def dt (h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun s => h s x) t

/-- Space derivative. -/
noncomputable def dx (h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun y => h t y) x

/-- The Kardar-Parisi-Zhang equation with forcing `xi`. -/
def KPZ (nu lam : ℝ) (xi h : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, dt h t x = nu * dx (dx h) t x + lam / 2 * (dx h t x) ^ 2 + xi t x

/-- The heat equation with multiplicative forcing `c * xi`. -/
def HeatEq (nu c : ℝ) (xi Z : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, dt Z t x = nu * dx (dx Z) t x + c * xi t x * Z t x

/-- Twice continuously differentiable in time and space jointly. -/
def Smooth2 (h : ℝ → ℝ → ℝ) : Prop := ContDiff ℝ 2 (Function.uncurry h)

theorem main :
    -- the Cole-Hopf transform
    (∀ (nu lam : ℝ) (xi : ℝ → ℝ → ℝ), nu ≠ 0 → lam ≠ 0 →
      (∀ h, Smooth2 h →
        (KPZ nu lam xi h ↔
          HeatEq nu (lam / (2 * nu)) xi (fun t x => Real.exp (lam / (2 * nu) * h t x)))) ∧
      (∀ Z, Smooth2 Z → (∀ t x, 0 < Z t x) →
        (HeatEq nu (lam / (2 * nu)) xi Z ↔
          KPZ nu lam xi (fun t x => 2 * nu / lam * Real.log (Z t x))))) ∧
    -- invariance under tilts
    (∀ (nu lam c : ℝ) (xi h : ℝ → ℝ → ℝ), Smooth2 h → KPZ nu lam xi h →
      KPZ nu lam (fun t x => xi t (x + lam * c * t))
        (fun t x => h t (x + lam * c * t) + c * x + lam * c ^ 2 / 2 * t)) ∧
    -- scaling: heights by ε ^ b, space by ε, time by ε ^ z
    (∀ (nu lam b z ε : ℝ) (xi h : ℝ → ℝ → ℝ), 0 < ε → Smooth2 h → KPZ nu lam xi h →
      KPZ (ε ^ (2 - z) * nu) (ε ^ (2 - z - b) * lam)
        (fun t x => ε ^ (b - z) * xi (ε ^ (-z) * t) (ε ^ (-1 : ℝ) * x))
        (fun t x => ε ^ b * h (ε ^ (-z) * t) (ε ^ (-1 : ℝ) * x))) ∧
    -- the exponents which keep the nonlinearity and the variance |x| of Brownian increments
    (∀ b z : ℝ, (∀ ε x : ℝ, 0 < ε →
        ε ^ (2 - z - b) = 1 ∧ (ε ^ b) ^ 2 * |ε ^ (-1 : ℝ) * x| = |x|) ↔ b = 1 / 2 ∧ z = 3 / 2) := by
  sorry

end OMA.S_mo_303430
