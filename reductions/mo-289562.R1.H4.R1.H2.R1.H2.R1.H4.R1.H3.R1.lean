import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3` (open core of Goodearl-Warfield
Problem 2) into two classical theorem families and a further sharpened open core:
1. `H1` (Rainwater 1987, Left Fully Bounded Noetherian theorem, strictly extending commutative,
   module-finite-over-center, and PI Noetherian rings): if `R` is left FBN and right Noetherian
   and every simple left `R`-module has projective dimension at most `n`, then every cyclic right
   `R`-module has finite projective dimension.
2. `H2` (General Krull-dimension-1 Noetherian theorem, dropping the semiprime restriction):
   if `R` is left and right Noetherian with left Krull dimension at most `1` and every simple left
   `R`-module has projective dimension at most `n`, then every cyclic right `R`-module has finite
   projective dimension.
3. `H3` (Further sharpened open core): left and right Noetherian rings that are not semilocal,
   not left FBN, and not of left Krull dimension at most `1`.
-/

namespace OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1

open OMA.S_mo_289562

/-- Left FBN case (Rainwater 1987): over a left fully bounded, left and right Noetherian ring
`R`, a uniform bound `n ≥ 1` on projective dimensions of simple left `R`-modules implies every
cyclic right `R`-module has finite projective dimension. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    (∀ (P : Ideal R) [P.IsTwoSided],
      P ≠ ⊤ →
      (∀ a b : R, (∀ x : R, a * x * b ∈ P) → a ∈ P ∨ b ∈ P) →
      ∀ E : Submodule (R ⧸ P) (R ⧸ P),
        (∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ → E ⊓ L ≠ ⊥) →
        ∃ (Q : Ideal (R ⧸ P)) (_ : Q.IsTwoSided), Q ≠ ⊥ ∧ Q ≤ E) →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- General Krull-dimension-1 case (without semiprime): over any left and right Noetherian ring
`R` of left Krull dimension at most `1`, a uniform bound `n ≥ 1` on projective dimensions of
simple left `R`-modules implies every cyclic right `R`-module has finite projective dimension. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    HasKrullDevLe 1 (Set.univ : Set (Submodule R R)) →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Further sharpened open core: non-semilocal left and right Noetherian rings that are neither
left FBN nor of left Krull dimension at most `1`. -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    ¬ IsSemisimpleRing (R ⧸ Ring.jacobson R) →
    ¬ (∀ (P : Ideal R) [P.IsTwoSided],
        P ≠ ⊤ →
        (∀ a b : R, (∀ x : R, a * x * b ∈ P) → a ∈ P ∨ b ∈ P) →
        ∀ E : Submodule (R ⧸ P) (R ⧸ P),
          (∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ → E ⊓ L ≠ ⊥) →
          ∃ (Q : Ideal (R ⧸ P)) (_ : Q.IsTwoSided), Q ≠ ⊥ ∧ Q ≤ E) →
    ¬ HasKrullDevLe 1 (Set.univ : Set (Submodule R R)) →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

theorem main : H1 → H2 → H3 → OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 R _ _ _ n hn hsemi _ _ hsimp
  by_cases hfbn :
      ∀ (P : Ideal R) [P.IsTwoSided],
        P ≠ ⊤ →
        (∀ a b : R, (∀ x : R, a * x * b ∈ P) → a ∈ P ∨ b ∈ P) →
        ∀ E : Submodule (R ⧸ P) (R ⧸ P),
          (∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ → E ⊓ L ≠ ⊥) →
          ∃ (Q : Ideal (R ⧸ P)) (_ : Q.IsTwoSided), Q ≠ ⊥ ∧ Q ≤ E
  · exact h1 R n hn hfbn hsimp
  · by_cases hkrull : HasKrullDevLe 1 (Set.univ : Set (Submodule R R))
    · exact h2 R n hn hkrull hsimp
    · exact h3 R n hn hsemi hfbn hkrull hsimp

end OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
