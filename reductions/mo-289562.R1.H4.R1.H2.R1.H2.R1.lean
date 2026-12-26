import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H4_R1_H2_R1.H2` (finiteness core of Goodearl-Warfield
Problem 2) into three classical theorems and a sharpened non-semilocal open core:
1. `H1` (Semilocal Noetherian theorem, covering Artinian, local, and semiprimary rings):
   if `R ⧸ Ring.jacobson R` is semisimple and every simple left `R`-module has projective
   dimension at most `n`, then `leftGlobalDim R < ⊤`.
2. `H2` (Krull-dimension-1 Noetherian domain theorem):
   if `R` is a left and right Noetherian domain with `HasKrullDevLe 1 Set.univ` and every
   simple left `R`-module has projective dimension at most `n`, then `leftGlobalDim R < ⊤`.
3. `H3` (Pointwise right-regularity upgrade of McConnell-Robson Corollary 7.1.14):
   if every simple left `R`-module has projective dimension at most `n` and every cyclic right
   `R`-module `Rᵐᵒᵖ ⧸ J` has finite projective dimension (without assuming a uniform bound),
   then `leftGlobalDim R < ⊤`.
4. `H4` (Sharpened open core):
   for left and right Noetherian rings that are neither semilocal nor domains of left Krull
   dimension at most `1`, a uniform bound `n ≥ 1` on projective dimensions of simple left
   modules implies every cyclic right module has finite projective dimension.
-/

namespace OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1

open OMA.S_mo_289562

/-- Semilocal left and right Noetherian case of the finiteness core. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    IsSemisimpleRing (R ⧸ Ring.jacobson R) →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    leftGlobalDim R < ⊤

/-- Krull-dimension-1 left and right Noetherian domain case of the finiteness core. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    IsDomain R →
    HasKrullDevLe 1 (Set.univ : Set (Submodule R R)) →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    leftGlobalDim R < ⊤

/-- Pointwise right-regularity implies global finiteness under a uniform bound on simple left
modules. -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    (∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤) →
    leftGlobalDim R < ⊤

/-- Sharpened open core: non-semilocal, non-(Krull-dim-1 domain) left and right Noetherian rings
with simple left modules of projective dimension at most `n` have finite projective dimension for
every cyclic right module. -/
def H4 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    ¬ IsSemisimpleRing (R ⧸ Ring.jacobson R) →
    ¬ (IsDomain R ∧ HasKrullDevLe 1 (Set.univ : Set (Submodule R R))) →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_289562_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 R _ _ _ n hn hsimp
  by_cases hsemi : IsSemisimpleRing (R ⧸ Ring.jacobson R)
  · exact h1 R n hn hsemi hsimp
  · by_cases hdom : IsDomain R ∧ HasKrullDevLe 1 (Set.univ : Set (Submodule R R))
    · exact h2 R n hn hdom.1 hdom.2 hsimp
    · exact h3 R n hn hsimp (h4 R n hn hsemi hdom hsimp)

end OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1
