import Mathlib

/-!
# Algebraic versus holomorphic de Rham complex on the multiplicative group

Source: https://mathoverflow.net/questions/296788
Credit: @Kay0k1

The last question of the post asks whether the algebraic de Rham complex computes the derived
push forward of the analytic one. This is the case X = G_m over C, on global sections.
(1) Every holomorphic function on the punctured plane is, up to a unique multiple c / z, the
derivative of a holomorphic function. (2) Functions with zero derivative are constant.
(3) A Laurent polynomial has an algebraic primitive exactly when its coefficient of 1 / z is zero,
exactly when it has a holomorphic primitive. (4) The class c of a Laurent polynomial is that
coefficient. So the comparison map is an isomorphism in degrees 0 and 1.
-/

namespace OMA.S_mo_296788

noncomputable def ev (a : ℤ →₀ ℂ) (z : ℂ) : ℂ := a.sum fun n c => c * z ^ n

def AlgExact (a : ℤ →₀ ℂ) : Prop :=
  ∃ b : ℤ →₀ ℂ, ∀ n : ℤ, a n = ((n : ℂ) + 1) * b (n + 1)

def HolExact (f : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, ∀ z : ℂ, z ≠ 0 → HasDerivAt F (f z) z

theorem main :
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f {0}ᶜ → ∃! c : ℂ, HolExact (fun z => f z - c / z)) ∧
    (∀ F : ℂ → ℂ, (∀ z : ℂ, z ≠ 0 → HasDerivAt F 0 z) →
      ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → F z = F w) ∧
    (∀ a : ℤ →₀ ℂ, (AlgExact a ↔ a (-1) = 0) ∧ (HolExact (ev a) ↔ a (-1) = 0)) ∧
    (∀ a : ℤ →₀ ℂ, HolExact (fun z => ev a z - a (-1) / z)) := by
  sorry

end OMA.S_mo_296788
