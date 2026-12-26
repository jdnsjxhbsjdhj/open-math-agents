import OMAReductions.R_mo_289562_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H4_R1.H2` (Goodearl-Warfield Problem 2) via
McConnell-Robson Corollary 7.1.14:
1. `H1` (McConnell-Robson Corollary 7.1.14): for any left and right Noetherian ring `R` with
   finite left global dimension (`leftGlobalDim R < ⊤`), if every simple left `R`-module has
   projective dimension at most `n`, then every cyclic left `R`-module `R ⧸ I` has projective
   dimension at most `n`.
2. `H2` (finiteness core): for any left and right Noetherian ring `R` and `n ≥ 1`, if every
   simple left `R`-module has projective dimension at most `n`, then `leftGlobalDim R < ⊤`.
-/

namespace OMA.R_mo_289562_R1_H4_R1_H2_R1

open OMA.S_mo_289562

/-- McConnell-Robson Corollary 7.1.14: over a left and right Noetherian ring of finite left
global dimension, a uniform bound `n` on the projective dimensions of simple left modules
implies the same bound on all cyclic left modules. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    leftGlobalDim R < ⊤ →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ I : Submodule R R, projDim R (ModuleCat.of R (R ⧸ I)) ≤ (n : ℕ∞)

/-- Finiteness core of Goodearl-Warfield Problem 2 (`n ≥ 1`): over a left and right Noetherian
ring, if every simple left module has projective dimension at most `n`, then the left global
dimension is finite. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    leftGlobalDim R < ⊤

theorem main : H1 → H2 → OMA.R_mo_289562_R1_H4_R1.H2 :=
  fun h1 h2 R _ _ _ n hn hsimp => h1 R n (h2 R n hn hsimp) hsimp

end OMA.R_mo_289562_R1_H4_R1_H2_R1
