import Mathlib

/-!
# A nonprincipal ultrafilter on the naturals yields an undetermined game

Source: https://mathoverflow.net/questions/179366
Credit: @Kay0k1

Two players alternately play naturals x 0, x 1, x 2, ... The moves cut the naturals into
consecutive blocks with cut points cut x k = x 0 + ... + x k + k. Player I owns the even
blocks. Player I wins iff the union of the even blocks lies in the ultrafilter U.
This game is determined exactly when U is principal.

Scope: a theorem about Gale-Stewart games. It formalizes the obstruction that a forcing
adding a nonprincipal ultrafilter on the naturals cannot preserve determinacy. Forcing and
models of ZF are not formalized.
-/

namespace OMA.S_mo_179366

theorem main :
    ∀ U : Ultrafilter ℕ,
      let cut : (ℕ → ℕ) → ℕ → ℕ := fun x k => (∑ i ∈ Finset.range (k + 1), x i) + k
      let A : Set (ℕ → ℕ) :=
        {x | {m : ℕ | Even ((Finset.range (m + 1)).filter (fun k => cut x k ≤ m)).card} ∈ U}
      ((∃ σ : List ℕ → ℕ, ∀ x : ℕ → ℕ,
          (∀ n, x (2 * n) = σ ((List.range (2 * n)).map x)) → x ∈ A) ∨
        (∃ τ : List ℕ → ℕ, ∀ x : ℕ → ℕ,
          (∀ n, x (2 * n + 1) = τ ((List.range (2 * n + 1)).map x)) → x ∉ A)) ↔
      ∃ a : ℕ, U = pure a := by
  sorry

end OMA.S_mo_179366
