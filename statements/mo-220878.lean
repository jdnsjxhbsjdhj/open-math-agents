import Mathlib

/-!
Source: https://mathoverflow.net/questions/220878
Credit: @Kay0k1

Conditional Weil formula on a normalized Lefschetz string. From star exchanging raising and lowering, the sl2 lowering coefficients and the primitive endpoint value, derive all factorial coefficients. The quaternionic geometric identities are assumptions.
-/

namespace OMA.S_mo_220878

theorem main :
  ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (m : ℕ)
    (u v : ℕ → V) (star lower : V →ₗ[ℚ] V),
    (m.factorial : ℚ) • star (u 0) = v m →
    (∀ i, i < m → star (u (i+1)) = lower (star (u i))) →
    (∀ j, j < m → lower (v (j+1)) = ((j+1 : ℕ) * (m-j) : ℕ) • v j) →
    ∀ i, i ≤ m → ((m-i).factorial : ℚ) • star (u i) = (i.factorial : ℚ) • v (m-i) := by
  sorry

end OMA.S_mo_220878
