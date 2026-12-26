import OMAStatements.S_mo_289562
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of MathOverflow 289562 (Goodearl and Warfield, 2004):
1. `H1` isolates the `n ≤ 1` (semisimple and hereditary Noetherian) cases of the Krull vs
   global dimension inequality, while `H2` isolates the `n ≥ 2` open core.
2. `H3` isolates the `0`-dimensional (semisimple detection) case of the simple-module global
   dimension equality, while `H4` isolates the `n ≥ 1` open core.
-/

namespace OMA.R_mo_289562_R1

open OMA.S_mo_289562

/-- Semisimple and hereditary cases of Goodearl-Warfield Problem 1 (`n ≤ 1`). -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    n ≤ 1 → leftGlobalDim R ≤ (n : ℕ∞) →
    HasKrullDevLe n (Set.univ : Set (Submodule R R))

/-- Higher global dimension core of Goodearl-Warfield Problem 1 (`n ≥ 2`). -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n → leftGlobalDim R ≤ (n : ℕ∞) →
    HasKrullDevLe n (Set.univ : Set (Submodule R R))

/-- Semisimple detection base case of Goodearl-Warfield Problem 2 (`sup = 0`). -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) = 0) →
    leftGlobalDim R = 0

/-- Positive dimension core of Goodearl-Warfield Problem 2 (`n ≥ 1`). -/
def H4 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    leftGlobalDim R ≤ (n : ℕ∞)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_289562.main := by
  intro h1 h2 h3 h4
  constructor
  · intro R _ _ _ n hgd
    by_cases hn : n ≤ 1
    · exact h1 R n hn hgd
    · exact h2 R n (by omega) hgd
  · intro R _ _ _
    apply le_antisymm
    · set s : ℕ∞ :=
        ⨆ (S : Type) (_ : AddCommGroup S) (_ : Module R S) (_ : IsSimpleModule R S),
          projDim R (ModuleCat.of R S)
      cases hs : s with
      | top => exact le_top
      | coe m =>
        have hle : ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
            projDim R (ModuleCat.of R S) ≤ (m : ℕ∞) := by
          intro S hAdd hMod hSimp
          rw [← hs]
          exact le_iSup_of_le S (le_iSup_of_le hAdd (le_iSup_of_le hMod (le_iSup_of_le hSimp le_rfl)))
        cases m with
        | zero =>
          have h0 : ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
              projDim R (ModuleCat.of R S) = 0 := fun S _ _ _ =>
            le_antisymm (hle S) bot_le
          simpa using (h3 R h0).le
        | succ k =>
          exact h4 R (k + 1) (Nat.succ_pos k) hle
    · exact iSup_le fun S => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
        le_iSup (projDim R) (ModuleCat.of R S)

end OMA.R_mo_289562_R1
