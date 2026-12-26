import Mathlib

/-!
# Zariski's lemma for the special fibre: the canonical class of a minimal model is a multiple of the fibre

Source: https://mathoverflow.net/questions/149258

The post takes a projective threefold X over a complete discrete valuation ring of mixed characteristic whose
generic fibre is a K3 surface, assumes that X is a semistable minimal model, and asks whether the special fibre
is a combinatorial K3 surface (type I, II or III), as it is over the complex numbers by Kulikov, Persson and
Pinkham. The first step of that theorem is that the canonical class of X is trivial. `main` proves the
intersection theoretic statement behind this step, which does not depend on the characteristic.

Let the special fibre be the sum of m i * V i over the components V i, let H be ample and M i j = V i . V j . H.
Then M is symmetric, M i j ≥ 0 for i ≠ j, m i > 0, the sum of M i j * m j over j is 0 (the fibre is a principal
divisor) and the fibre is connected: every proper non empty set of components meets its complement.
1. The form a ↦ sum of a i * M i j * a j is negative semidefinite (Zariski's lemma).
2. It vanishes exactly on the multiples of the fibre.
3. If a vertical divisor sum of a i * V i is nef on the special fibre (sum of M i j * a j ≥ 0 for all i), then
   it is a rational multiple of the fibre. For a = the canonical divisor of a minimal model, whose generic
   fibre has trivial canonical class, this says that the canonical class of X is trivial.
-/

namespace OMA.S_mo_149258

theorem main :
    ∀ (ι : Type) [Fintype ι] (M : ι → ι → ℚ) (m : ι → ℚ),
      (∀ i j, M i j = M j i) → (∀ i j, i ≠ j → 0 ≤ M i j) → (∀ i, 0 < m i) →
      (∀ i, ∑ j, M i j * m j = 0) →
      (∀ S : Set ι, S.Nonempty → S ≠ Set.univ → ∃ i ∈ S, ∃ j, j ∉ S ∧ M i j ≠ 0) →
      -- 1. negative semidefinite
      (∀ a : ι → ℚ, ∑ i, ∑ j, a i * M i j * a j ≤ 0) ∧
      -- 2. the kernel is spanned by the fibre
      (∀ a : ι → ℚ, ∑ i, ∑ j, a i * M i j * a j = 0 ↔ ∃ c : ℚ, ∀ i, a i = c * m i) ∧
      -- 3. a nef vertical divisor is a multiple of the fibre
      (∀ a : ι → ℚ, (∀ i, 0 ≤ ∑ j, M i j * a j) → ∃ c : ℚ, ∀ i, a i = c * m i) := by
  sorry

end OMA.S_mo_149258
