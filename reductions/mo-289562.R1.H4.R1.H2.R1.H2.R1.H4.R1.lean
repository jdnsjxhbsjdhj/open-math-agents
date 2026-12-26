import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1.H4` (sharpened open core of
Goodearl-Warfield Problem 2) into two classical theorem families and a further sharpened open core:
1. `H1` (Module-finite algebras over their center, including all commutative Noetherian rings,
   Azumaya algebras, and orders over Dedekind domains): if `R` is finitely generated as a module
   over `Subring.center R` and every simple left `R`-module has projective dimension at most `n`,
   then every cyclic right `R`-module has finite projective dimension.
2. `H2` (Semiprime Krull-dimension-1 Noetherian rings, extending the domain case via Goldie's
   regular-element theorem): if `R` is semiprime with left Krull dimension at most `1` and every
   simple left `R`-module has projective dimension at most `n`, then every cyclic right `R`-module
   has finite projective dimension.
3. `H3` (Further sharpened open core): left and right Noetherian rings that are not semilocal,
   not module-finite over their center, and not semiprime of left Krull dimension at most `1`.
-/

namespace OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1

open OMA.S_mo_289562

/-- Module-finite over center case: over a left and right Noetherian ring `R` finitely
generated as a module over `Subring.center R`, a uniform bound `n ≥ 1` on projective dimensions
of simple left `R`-modules implies every cyclic right `R`-module has finite projective
dimension. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    Module.Finite (Subring.center R) R →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Semiprime Krull-dimension-1 case: over a semiprime left and right Noetherian ring `R`
of left Krull dimension at most `1`, a uniform bound `n ≥ 1` on projective dimensions of simple
left `R`-modules implies every cyclic right `R`-module has finite projective dimension. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    (∀ a : R, (∀ x : R, a * x * a = 0) → a = 0) →
    HasKrullDevLe 1 (Set.univ : Set (Submodule R R)) →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Further sharpened open core: non-semilocal left and right Noetherian rings that are neither
module-finite over their center nor semiprime of left Krull dimension at most `1`. -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    ¬ IsSemisimpleRing (R ⧸ Ring.jacobson R) →
    ¬ Module.Finite (Subring.center R) R →
    ¬ ((∀ a : R, (∀ x : R, a * x * a = 0) → a = 0) ∧
        HasKrullDevLe 1 (Set.univ : Set (Submodule R R))) →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

theorem main : H1 → H2 → H3 → OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 R _ _ _ n hn hsemi _ hsimp
  by_cases hfin : Module.Finite (Subring.center R) R
  · exact h1 R n hn hfin hsimp
  · by_cases hsp : (∀ a : R, (∀ x : R, a * x * a = 0) → a = 0) ∧
        HasKrullDevLe 1 (Set.univ : Set (Submodule R R))
    · exact h2 R n hn hsp.1 hsp.2 hsimp
    · exact h3 R n hn hsemi hfin hsp hsimp

end OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1
