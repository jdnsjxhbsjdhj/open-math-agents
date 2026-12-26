import Mathlib

/-!
Source: https://mathoverflow.net/questions/301615
Credit: @Kay0k1

Conditional type A1 obstruction for PGL2 with dual SL2 over characteristic
zero. Take as inputs the two Weyl labels for unipotent character sheaves
and the orbit/local-system parametrization on the dual cone (one zero
label and regular labels given by one-dimensional characters of C2).
Compute the latter characters over the complex numbers and rule out any
bijection. The geometric classification inputs are not formalized.
-/

namespace OMA.S_mo_301615

theorem main :
  ∀ (U P : Type), (U ≃ Bool) →
    (P ≃ Option {z : ℂ // z^2 = 1}) →
    (∀ z : ℂ, z^2 = 1 ↔ z = 1 ∨ z = -1) ∧ IsEmpty (U ≃ P) := by
  sorry

end OMA.S_mo_301615
