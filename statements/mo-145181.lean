import Mathlib

/-!
Source: https://mathoverflow.net/questions/145181
Credit: @Kay0k1

Conditional reduced spin AHSS obstruction for CP² in total degree three. Given a sole filtration piece at (2,1) and incoming d₂ sending the integral generator to one mod two, its cokernel and the filtered group vanish, while the E₂ term survives odd localization. The differential and convergence are topological inputs.
-/

namespace OMA.S_mo_145181

theorem main :
  ∀ {B : Type} [AddCommGroup B] (d : ℤ →+ ZMod 2) (q : ZMod 2 →+ B),
    d 1 = 1 → (∀ n, q (d n) = 0) → Function.Surjective q →
    (∀ b : B, b = 0) ∧ (∀ k : ℕ, Odd k → k • (1 : ZMod 2) ≠ 0) := by
  sorry

end OMA.S_mo_145181
