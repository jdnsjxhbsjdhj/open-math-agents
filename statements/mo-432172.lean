import Mathlib

/- Euler characteristic obstruction for the closed boundary surgery interpretation. Replacing the incoming sphere times disk by disk times outgoing sphere forces any matching handle list to have even length. This uses Euler additivity, sphere values and the cell contribution per Weinstein handle as numerical inputs. It does not treat an attachment to a manifold with boundary or construct symplectic handles. -/
namespace OMA.S_mo_432172


theorem main : ∀ (a b common : ℤ) (p q : ℕ) (handles : List ℕ),
    a = common + (1 + (-1 : ℤ)^p) →
    b = common + (1 + (-1 : ℤ)^q) →
    b = a + (handles.map (fun k => (-1 : ℤ)^k)).sum →
    Even handles.length ∧ (b = a ↔ (Even p ↔ Even q)) := by
  sorry

end OMA.S_mo_432172
