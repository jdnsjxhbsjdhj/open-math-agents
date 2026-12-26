import Mathlib

/-!
# Local finiteness of chambers bounds the models met along a convergent sequence

Source: https://mathoverflow.net/questions/283210
Credit: @Kay0k1

The question: for klt pairs (X, Delta_i) with classes converging to a non pseudo-effective class
rho, can the resulting Mori fibre spaces form an infinite sequence of models. The mechanism that
decides this is the chamber structure of the space of classes: each model is the output on a
chamber, and finiteness of models near rho is local finiteness of the chamber decomposition at
rho. Main proves both sides in the abstract setting. First, if a family of chambers C i in a
topological space is locally finite, then along any sequence converging to rho only finitely many
chambers are met from some index on. Second, without local finiteness this fails: on the real
line there are pairwise disjoint chambers C n and a sequence converging to 0 whose n-th term lies
in C n, so infinitely many different chambers are met. Scope: this is the topological skeleton
only. Pairs, the minimal model program, Mori fibre spaces, Sarkisov links and the actual local
finiteness of the chamber decomposition near a non pseudo-effective class are not formalized, so
the question is not answered. Partial fit.
-/

namespace OMA.S_mo_283210

theorem main :
    (∀ (V : Type) [TopologicalSpace V] (ι : Type) (C : ι → Set V), LocallyFinite C →
      ∀ (x : ℕ → V) (ρ : V), Filter.Tendsto x Filter.atTop (nhds ρ) →
        ∃ s : Finset ι, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i : ι, x n ∈ C i → i ∈ s) ∧
    (∃ C : ℕ → Set ℝ, (∀ i j : ℕ, i ≠ j → Disjoint (C i) (C j)) ∧
      ∃ x : ℕ → ℝ, Filter.Tendsto x Filter.atTop (nhds 0) ∧ ∀ n : ℕ, x n ∈ C n) := by
  sorry

end OMA.S_mo_283210
