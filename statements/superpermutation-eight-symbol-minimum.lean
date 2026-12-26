import Mathlib

/-!
# Minimum length of an eight-symbol superpermutation

Source: https://superpermutations.com/n/8
Credit: @IamSteveV
-/

namespace OMA.S_superpermutation_eight_symbol_minimum

/-- `w` is a superpermutation on `8` symbols: every permutation of `Fin 8`, read off as a list,
appears as a contiguous sublist of `w`. -/
def IsSuperperm (w : List (Fin 8)) : Prop :=
  ∀ σ : Equiv.Perm (Fin 8), (List.ofFn (fun i => σ i)) <:+: w

/-- The minimum length of an `8`-symbol superpermutation lies in `[46134, 46173]` (Jakub
Halfar's Lean-verified lower bound; Tholsh's explicit word `W-0078` as upper bound, per the
Superpermutation Almanac). -/
theorem main : ∃ L : ℕ,
    IsLeast {n : ℕ | ∃ w : List (Fin 8), w.length = n ∧ IsSuperperm w} L ∧
      46134 ≤ L ∧ L ≤ 46173 := by
  sorry

end OMA.S_superpermutation_eight_symbol_minimum
