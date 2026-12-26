import OMAReductions.R_mo_289562_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1.H4` via Auslander's global dimension theorem:
1. `H1` (Auslander's theorem): for any ring `R` and `n : ℕ`, if every cyclic left `R`-module
   `R ⧸ I` has projective dimension at most `n`, then `leftGlobalDim R ≤ n`.
2. `H2`: for any left and right Noetherian ring `R` and `n ≥ 1`, if every simple left `R`-module
   has projective dimension at most `n`, then every cyclic left `R`-module `R ⧸ I` has projective
   dimension at most `n`.
-/

namespace OMA.R_mo_289562_R1_H4_R1

open OMA.S_mo_289562

/-- Auslander's theorem: `leftGlobalDim R ≤ n` follows from `projDim R (R ⧸ I) ≤ n`
for all left ideals `I : Submodule R R`. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] (n : ℕ),
    (∀ I : Submodule R R, projDim R (ModuleCat.of R (R ⧸ I)) ≤ (n : ℕ∞)) →
    leftGlobalDim R ≤ (n : ℕ∞)

/-- Cyclic-from-simple core of Goodearl-Warfield Problem 2 (`n ≥ 1`). -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ I : Submodule R R, projDim R (ModuleCat.of R (R ⧸ I)) ≤ (n : ℕ∞)

theorem main : H1 → H2 → OMA.R_mo_289562_R1.H4 := fun h1 h2 R _ _ _ n hn hsimp =>
  h1 R n (h2 R n hn hsimp)

end OMA.R_mo_289562_R1_H4_R1
