import Mathlib

/-!
# Finite-dimensional state spaces force a conformal field theory to be topological

Source: https://mathoverflow.net/questions/431909
Credit: @Kay0k1

The infinitesimal annuli of an axiomatic CFT act on the state space V by operators L n obeying the
Virasoro relations with a central operator c (one copy for each chirality).

1. If V is finite dimensional then every L n and c vanish in both chiral copies, so the Hamiltonian
   L 0 + L' 0 and the momentum L 0 - L' 0 are zero and annuli carry no conformal dependence.
2. In every representation L (-n) raises the L 0 eigenvalue by n (the towers in the spectrum).
3. Nontrivial representations exist in infinite dimension.
-/

namespace OMA.S_mo_431909

/-- The Virasoro relations for operators L n with central operator c. -/
def IsVirasoro {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (L : ℤ → Module.End K V) (c : Module.End K V) : Prop :=
  ∀ m n : ℤ, L m * L n - L n * L m =
    ((m - n : ℤ) : K) • L (m + n) + (if m + n = 0 then (((m : K) ^ 3 - m) / 12) • c else 0)

theorem main :
    (∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (L L' : ℤ → Module.End K V) (c c' : Module.End K V),
      IsVirasoro L c → IsVirasoro L' c' →
      (∀ n, L n = 0) ∧ (∀ n, L' n = 0) ∧ c = 0 ∧ c' = 0 ∧ L 0 + L' 0 = 0 ∧ L 0 - L' 0 = 0) ∧
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
      (L : ℤ → Module.End K V) (c : Module.End K V), IsVirasoro L c →
      ∀ (h : K) (n : ℤ) (v : V), L 0 v = h • v → L 0 (L (-n) v) = (h + n) • L (-n) v) ∧
    (∀ (K : Type) [Field K] [CharZero K],
      ∃ L : ℤ → Module.End K (ℤ →₀ K), IsVirasoro L 0 ∧ (∀ n, L n ≠ 0) ∧
        ∀ j : ℤ, L 0 (Finsupp.single j 1) = (-(j : K)) • Finsupp.single j 1) := by
  sorry

end OMA.S_mo_431909
