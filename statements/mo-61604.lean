import Mathlib

/- Exactness of the connecting construction common to cochain realizations. In a short exact row with compatible differentials a cocycle has a closed lift precisely when the differential of any chosen lift comes from a boundary in the kernel complex. This is a local diagram chase, without a universal construction of cohomology theories. -/
namespace OMA.S_mo_61604

theorem main : ∀ (A B C A' B' : Type) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B']
    (i : A →+ B) (p : B →+ C) (j : A' →+ B') (d : A →+ A') (e : B →+ B'),
    (∀ b, p b = 0 ↔ ∃ a, i a = b) → Function.Injective j →
    (∀ a, e (i a) = j (d a)) →
    ∀ (b : B) (z : A'), j z = e b →
    ((∃ a, d a = z) ↔ ∃ b₀, p b₀ = p b ∧ e b₀ = 0) := by
  sorry

end OMA.S_mo_61604
