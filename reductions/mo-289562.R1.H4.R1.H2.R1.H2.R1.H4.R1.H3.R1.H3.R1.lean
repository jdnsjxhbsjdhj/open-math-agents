import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3` (open core of
Goodearl-Warfield Problem 2) into two classical theorem families and a further sharpened open core:
1. `H1` (Positively graded Noetherian rings with semilocal degree-0 subring, including all
   connected N-graded Noetherian algebras such as Artin-Schelter regular algebras, Sklyanin
   algebras, quantum affine spaces, and homogenized Weyl algebras): if `R` admits an N-grading
   whose degree-0 part `A 0` is semilocal and every simple left `R`-module has projective dimension
   at most `n`, then every cyclic right `R`-module has finite projective dimension.
2. `H2` (Polynomial rings over a ring of finite left global dimension, via Hilbert's Syzygy
   Theorem and left-right Noetherian symmetry, covering e.g. `A_1(Q)[x]`): if `R ≃+* Polynomial S`
   for a ring `S` with `leftGlobalDim S < ⊤`, then every cyclic right `R`-module has finite
   projective dimension.
3. `H3` (Further sharpened open core): left and right Noetherian rings that are not semilocal,
   not left FBN, not of left Krull dimension at most `1`, not N-graded with semilocal degree-0
   part, and not polynomial rings over a ring of finite left global dimension.
-/

namespace OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1

open OMA.S_mo_289562

/-- Positively graded Noetherian case with semilocal degree-0 subring: if `R` is left and right
Noetherian, admits an `ℕ`-grading `A` with `A 0` semilocal, and every simple left `R`-module has
projective dimension at most `n`, then every cyclic right `R`-module has finite projective
dimension. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    (∃ (A : ℕ → AddSubgroup R) (_ : GradedRing A),
      IsSemisimpleRing (A 0 ⧸ Ring.jacobson (A 0))) →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Polynomial-ring case (Hilbert's Syzygy Theorem + Noetherian symmetry): if a left and right
Noetherian ring `R` is isomorphic to `Polynomial S` for a ring `S` of finite left global dimension,
then every cyclic right `R`-module has finite projective dimension. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (S : Type) (_ : Ring S), Nonempty (R ≃+* Polynomial S) ∧ leftGlobalDim S < ⊤) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Further sharpened open core: non-semilocal, non-left-FBN, Krull-dimension-greater-than-1 left
and right Noetherian rings that are neither `ℕ`-graded with semilocal degree-0 part nor polynomial
rings over a ring of finite left global dimension. -/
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
    ¬ (∃ (A : ℕ → AddSubgroup R) (_ : GradedRing A),
        IsSemisimpleRing (A 0 ⧸ Ring.jacobson (A 0))) →
    ¬ (∃ (S : Type) (_ : Ring S), Nonempty (R ≃+* Polynomial S) ∧ leftGlobalDim S < ⊤) →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

theorem main :
    H1 → H2 → H3 → OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 R _ _ _ n hn hsemi hfbn hkrull hsimp
  by_cases hgr :
      ∃ (A : ℕ → AddSubgroup R) (_ : GradedRing A),
        IsSemisimpleRing (A 0 ⧸ Ring.jacobson (A 0))
  · exact h1 R n hn hgr hsimp
  · by_cases hpoly :
        ∃ (S : Type) (_ : Ring S), Nonempty (R ≃+* Polynomial S) ∧ leftGlobalDim S < ⊤
    · exact h2 R hpoly
    · exact h3 R n hn hsemi hfbn hkrull hgr hpoly hsimp

end OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
