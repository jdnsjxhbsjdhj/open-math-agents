import Mathlib

/-!
Source: https://mathoverflow.net/questions/195302
Credit: @Kay0k1

Degree-one obstruction for the complex of MO 195254. In an abstract
real form model, wedge with alpha kills every function multiple of alpha.
Assuming arbitrarily many point-interpolating multiples (geometrically
from disjoint bump functions and transverse evaluations), the degree-one
kernel has infinite dimension. There are no incoming boundaries in this
degree. The smooth bump construction and higher Reeb groups are omitted.
-/

namespace OMA.S_mo_195302

theorem main :
  ∀ (V W U : Type) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    (wedge : V →ₗ[ℝ] W) (d : W →ₗ[ℝ] U)
    (multiple : ℕ → V) (ev : ℕ → V →ₗ[ℝ] ℝ),
    (∀ i, wedge (multiple i) = 0) →
    (∀ i j, ev i (multiple j) = if i = j then 1 else 0) →
    ¬ FiniteDimensional ℝ (LinearMap.ker (d.comp wedge)) := by
  sorry

end OMA.S_mo_195302
