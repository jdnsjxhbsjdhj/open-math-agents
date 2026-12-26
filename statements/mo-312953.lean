import Mathlib

/-!
# A formal power series with zero radius of convergence

Source: https://mathoverflow.net/questions/312953
Credit: @Kay0k1

The post asks how the cohomology of the formal neighbourhood of a compact submanifold Z
compares with the cohomology of a small open (tubular) neighbourhood U. The comparison map
goes from convergent data on U to formal data along Z, and the basic reason it cannot be
an isomorphism in general is that formal power series in the normal coordinate need not
converge on any neighbourhood. Main proves the sharpest one-variable instance: the formal
series with coefficients n! diverges at every nonzero complex point z, so it is a formal
function along the origin that is the expansion of no holomorphic function on any open
neighbourhood (its radius of convergence is zero).
Scope: only this one-variable divergence fact, which shows that formal functions are
strictly more than germs of holomorphic functions. No sheaf cohomology, no formal
neighbourhood of a projective line and no vanishing comparison is formalized; the question
about deducing vanishing in one group from the other is not decided. Weak fit, flagged.
-/

namespace OMA.S_mo_312953

theorem main :
    ∀ z : ℂ, z ≠ 0 → ¬ Summable (fun n : ℕ => (n.factorial : ℂ) * z ^ n) := by
  sorry

end OMA.S_mo_312953
