import OMAStatements.S_mo_453662

/-!
# Eventual Window Envelope `(log x)^2 ≤ h(x) ≤ x / 2` and `h(x) → +∞` for mo-453662

Every admissible interval function `h : ℝ → ℝ` in `mo-453662` (`h > 0`, `h =o[atTop] id`, and
`(log x)^a =o[atTop] h` for all `a > 0`) eventually satisfies `(Real.log x)^2 ≤ h x ≤ x / 2` and
`Tendsto h atTop atTop`.
-/

namespace OMA.R_mo_453662_R1

open Filter Asymptotics OMA.S_mo_453662

/-- Eventual bounds `(Real.log x)^2 ≤ h x ≤ x / 2` and divergence `Tendsto h atTop atTop`. -/
def H1 : Prop :=
  ∀ h : ℝ → ℝ,
    (∀ x : ℝ, 0 < x → 0 < h x) →
    h =o[atTop] (fun x : ℝ => x) →
    (∀ a : ℝ, 0 < a → (fun x : ℝ => Real.rpow (Real.log x) a) =o[atTop] h) →
    (∀ᶠ x : ℝ in atTop, (Real.log x) ^ 2 ≤ h x ∧ h x ≤ x / 2) ∧ Tendsto h atTop atTop

/-- Short-interval prime-number asymptotic equipped with `(Real.log x)^2 ≤ h x ≤ x / 2` and `h → +∞`. -/
def H2 : Prop :=
  ∀ h : ℝ → ℝ,
    (∀ x : ℝ, 0 < x → 0 < h x) →
    (∀ᶠ x : ℝ in atTop, (Real.log x) ^ 2 ≤ h x ∧ h x ≤ x / 2) →
    Tendsto h atTop atTop →
    h =o[atTop] (fun x : ℝ => x) →
    (∀ a : ℝ, 0 < a → (fun x : ℝ => Real.rpow (Real.log x) a) =o[atTop] h) →
    (fun x : ℝ => primeCount (x + h x) - primeCount x) ~[atTop]
      (fun x : ℝ => h x / Real.log x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_453662.main := by
  intro h1 h2 h hpos ho hpoly
  obtain ⟨henv, htend⟩ := h1 h hpos ho hpoly
  exact h2 h hpos henv htend ho hpoly

end OMA.R_mo_453662_R1
